//! 詰め連珠の受け役。登録した問題をユーザーが攻め側で解くとき、ユーザーの攻め手への受けを決める。
//!
//! 1. ユーザーの手を調べる: 五 → 正解 / 受け側の四を止めていない → 受け側の五で失敗 /
//!    脅し(四・三・ミセ・フクミ)でない → 失敗。
//! 2. ここまでの手順が登録した解答手順と同じなら、解答手順の受けをそのまま返す(探索なし)。
//! 3. 解答手順から外れたら、その手を初手に固定して VCT を調べる。
//!    - 詰みあり(別解の筋): 受けの最適化(①最長・②邪魔しない四ノビを使わない)で受けを選ぶ。
//!    - 詰みなし(不正解の筋): 攻め側の詰みが無くなる受けを探す。脅しを弱める受け・近い受けから順に調べる。
//!    - 決着しない: 時間内に一番よさそうな受け(詰みが見つからなかった受け)を返し、状態を Unknown にする。

use crate::board::{Board, Color};
use crate::defence::reply_weakens_last;
use crate::defopt::{optimize_defence, DefOptOptions};
use crate::vcf::{five_points_all, Vcf};
use crate::{solve_vct, SolveOptions, ThreatKind, VctStatus};
use renju_core::{Coord, Game, MoveEffect, PlayContext, Position, RuleSpec, Stone};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RespondStatus {
    /// ユーザーの手で五ができた(正解)
    Five,
    /// 打てない手(石の上・黒の禁手など)
    Illegal,
    /// 受け側の四を止めなかった: 受け側が五を打って終わり
    MissedBlock,
    /// 脅しでない手(失敗)
    NotThreat,
    /// 解答手順どおり(受けは解答手順の手)
    Book,
    /// 解答手順の外の四: 止めるだけ(探索しない)
    Forced,
    /// 解答手順の外だが詰みがある(別解の筋)
    Winning,
    /// 詰みが無くなる受けを見つけた(不正解の筋)
    Refuted,
    /// 時間内に決着しなかった
    Unknown,
}

#[derive(Clone, Debug)]
pub struct Response {
    pub status: RespondStatus,
    /// 受け側の応手(終わりのときは None。MissedBlock では受け側の五)
    pub reply: Option<Coord>,
    /// ユーザーの手の種類(脅しのとき)
    pub kind: Option<ThreatKind>,
    /// 別解の筋のとき、受けの後に攻め側が VCF に入るまでの手数の目安
    pub before_vcf: Option<usize>,
    pub elapsed: Duration,
    pub detail: String,
    /// 受けの後、攻め側に脅しが1つもない(攻めが続けられない)
    pub attacker_stuck: bool,
}

#[derive(Clone, Debug)]
pub struct RespondOptions {
    /// 解答手順の外で使う持ち時間。
    pub time_limit: Duration,
    /// 不正解の筋で、攻め側の詰みを調べる手数の上限(問題の手数 + 余裕)。0 なら上限なし。
    pub max_attacker_moves: u8,
    /// 四以外への受けは、最低でもこの時間(〜2倍のばらつき)考えたように見せる。
    /// 解答手順どおりの即答で「正解の筋」と分からないようにするため。
    pub min_think: Duration,
    /// 解答手順の受けをそのまま使う(受けの最適化を通して登録した問題)。false なら毎回選び直す。
    pub trust_book: bool,
}

impl Default for RespondOptions {
    fn default() -> Self {
        RespondOptions {
            time_limit: Duration::from_secs(5),
            max_attacker_moves: 0,
            min_think: Duration::ZERO,
            trust_book: true,
        }
    }
}

/// `start`(攻め側の手番の問題局面)から `history` を並べた局面で、最後の手(攻め側)への受けを決める。
/// `solution` は登録した解答手順(攻め側の手から交互)。
pub fn respond(
    start: &Position,
    attacker: Stone,
    solution: &[Coord],
    history: &[Coord],
    ro: &RespondOptions,
    cancel: Arc<AtomicBool>,
) -> Response {
    let t0 = Instant::now();
    let deadline = t0 + ro.time_limit;
    // 考えたように見せる時間(四への止め・終わりの判定は即答)
    let floor = {
        let n = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.subsec_nanos())
            .unwrap_or(0);
        ro.min_think + ro.min_think.mul_f64((n % 1000) as f64 / 1000.0)
    };
    let done = |status: RespondStatus, reply: Option<Coord>, kind, before_vcf, detail: String| {
        let slow = matches!(
            status,
            RespondStatus::Book | RespondStatus::Winning | RespondStatus::Refuted | RespondStatus::Unknown
        );
        if slow && reply.is_some() {
            let until = t0 + floor;
            let now = Instant::now();
            if until > now && !cancel.load(Ordering::Relaxed) {
                std::thread::sleep(until - now);
            }
        }
        let continues = slow || status == RespondStatus::Forced;
        let attacker_stuck = continues && reply.is_some_and(|r| no_threat_left(start, attacker, history, r));
        Response {
            status,
            reply,
            kind,
            before_vcf,
            elapsed: t0.elapsed(),
            detail,
            attacker_stuck,
        }
    };
    let Some((&m, prefix)) = history.split_last() else {
        return done(RespondStatus::Illegal, None, None, None, "手がありません".into());
    };
    if prefix.len() % 2 != 0 {
        return done(RespondStatus::Illegal, None, None, None, "最後の手が攻め側の手ではありません".into());
    }
    let Ok(mut g) = Game::from_position(Position::new(
        start.board().clone(),
        attacker,
        RuleSpec::Renju,
        PlayContext::FreePlay,
    )) else {
        return done(RespondStatus::Illegal, None, None, None, "局面が不正です".into());
    };
    for (i, &c) in prefix.iter().enumerate() {
        if g.play(c).is_err() {
            return done(RespondStatus::Illegal, None, None, None, format!("{}手目が打てません", i + 1));
        }
    }
    let here = g.position().clone();
    let a: Color = attacker.into();
    let d = a.opp();
    let mut b = Board::from_core(here.board());
    match here.inspect(m) {
        Err(e) => return done(RespondStatus::Illegal, None, None, None, e.to_string()),
        Ok(MoveEffect::Win { .. }) => return done(RespondStatus::Five, None, None, None, String::new()),
        Ok(_) => {}
    }
    // 受け側の四を止めていなければ、受け側が五を打つ
    let stops = five_points_all(&b, d);
    if !stops.is_empty() && !stops.contains(&m.index()) {
        let five = Coord::from_index(stops[0]).ok();
        return done(RespondStatus::MissedBlock, five, None, None, String::new());
    }
    // 受け側の活四(五の点が2つ)は片方しか止められない: 止めても残りの点で受け側が五
    if !stops.is_empty() {
        b.play(m.index(), a);
        let left = five_points_all(&b, d);
        b.undo();
        if let Some(&i) = left.first() {
            return done(RespondStatus::MissedBlock, Coord::from_index(i).ok(), None, None, String::new());
        }
    }
    let forced = !stops.is_empty();
    let kind = crate::classify(&here, attacker, m);
    if kind.is_none() && !forced {
        return done(RespondStatus::NotThreat, None, None, None, String::new());
    }
    // 解答手順どおり
    let on_book = history.len() < solution.len() && history.iter().zip(solution).all(|(x, y)| x == y);
    // 攻め側の四: 受けは止めるしかないので探索しない(止め点が禁手なら他の手で、次に攻め側が五)
    b.play(m.index(), a);
    let fives = five_points_all(&b, a);
    if !fives.is_empty() {
        let after = Position::new(b.to_core(), attacker.other(), RuleSpec::Renju, PlayContext::FreePlay);
        let ok = |i: usize| Coord::from_index(i).is_ok_and(|c| after.inspect(c) == Ok(MoveEffect::Continue));
        let book = on_book.then(|| solution[history.len()]).filter(|c| fives.contains(&c.index()) && ok(c.index()));
        let reply = book
            .or_else(|| fives.iter().copied().find(|&i| ok(i)).and_then(|i| Coord::from_index(i).ok()))
            .or_else(|| (0..225).find(|&i| b.is_empty(i) && ok(i)).and_then(|i| Coord::from_index(i).ok()));
        // 四への止めは解答手順どおりでも即答する(考えたふりをしない)
        return done(RespondStatus::Forced, reply, kind, None, String::new());
    }
    // 攻め側が四を打たないうちに受け側に四追いの勝ち(活三から四・四三など)があれば、受け側がそれを打つ。
    // 三やミセより四が先なので、攻めの脅しを止めるより優先する(以後も同じ判定で四追いを続ける)
    {
        let mut v = Vcf::with_table(16);
        v.set_limits(Instant::now() + Duration::from_millis(300), cancel.clone());
        let won = v.search(&mut b, d, 100_000);
        if let crate::vcf::VcfResult::Found(line) = won {
            let after = Position::new(b.to_core(), attacker.other(), RuleSpec::Renju, PlayContext::FreePlay);
            let first = line
                .relevant_points()
                .into_iter()
                .find(|&i| Coord::from_index(i).is_ok_and(|c| after.inspect(c).is_ok()))
                .and_then(|i| Coord::from_index(i).ok());
            if let Some(reply) = first {
                b.undo();
                return done(RespondStatus::Refuted, Some(reply), kind, None, "受け側の四追い".into());
            }
        }
    }
    b.undo();
    // 解答手順どおりのときの受け: 登録した手順の受けを使う。
    // ただし三・四・ミセ・フクミを止めていない(もっと粘る受けがある)など致命的な誤りなら、その場で読み直す
    let mut book_flawed = false;
    let book_reply = on_book.then(|| {
        let r = solution[history.len()];
        b.play(m.index(), a);
        let better = crate::defence::threat_not_stopped(&mut b, attacker, r, Duration::from_millis(1500));
        b.undo();
        match better {
            Some(c) => {
                book_flawed = true;
                c
            }
            None => r,
        }
    });
    if let Some(r) = book_reply.filter(|_| ro.trust_book && !book_flawed) {
        // 解答手順の受けのあと攻め側がすぐ四追いで勝つなら、どう受けても負けの局面。
        // 登録した受けが外止めなどの弱い受けのことがあるので、いちばん強い受け(中止めなど)を選び直す
        b.play(m.index(), a);
        b.play(r.index(), d);
        let mut v = Vcf::with_table(16);
        v.set_limits(Instant::now() + Duration::from_millis(300), cancel.clone());
        let lost = v.search(&mut b, a, 50_000).is_found();
        b.undo();
        let stronger = if lost {
            crate::defopt::strongest_lost_reply(&mut b, attacker, m.index(), Duration::from_millis(1500), cancel.clone())
                .map(|x| x.0)
        } else {
            None
        };
        b.undo();
        return done(RespondStatus::Book, Some(stronger.unwrap_or(r)), kind, None, String::new());
    }

    // この手を初手に固定して詰みを調べ、詰みがあれば受けの最適化(四追いまで最長・無駄な四ノビなし)で受けを選ぶ。
    // 解答手順どおりでも、受けの最適化を通していない手順ならこちらで選び直す
    let opt = SolveOptions {
        time_limit: ro.time_limit.mul_f64(0.5),
        tt_entries_log2: 20,
        root_moves: Some(vec![m.index()]),
        max_attacker_moves: if ro.max_attacker_moves > 0 {
            ro.max_attacker_moves
        } else {
            SolveOptions::default().max_attacker_moves
        },
        ..Default::default()
    };
    let r = solve_vct(&here, attacker, &opt, cancel.clone());
    if let (VctStatus::Proven, Some(proof)) = (r.status, r.proof.as_ref()) {
        // 別解の筋: 受けの最適化で最初の受けだけ使う
        let left = deadline.saturating_duration_since(Instant::now()).max(Duration::from_millis(500));
        let o = optimize_defence(
            &here,
            attacker,
            proof,
            &r.main_line,
            &SolveOptions::default(),
            &DefOptOptions {
                time_limit: left,
                prune: false,
                first_only: true,
            },
            cancel.clone(),
        );
        let reply = o.line.get(1).filter(|x| x.1 == attacker.other()).map(|x| x.0);
        let reply = reply.or(book_reply).or_else(|| any_block(&mut b, m, a, d));
        let bv = o.steps.first().and_then(|s| s.candidates.iter().find(|c| Some(c.mv) == reply).map(|c| c.before_vcf));
        let status = if on_book { RespondStatus::Book } else { RespondStatus::Winning };
        return done(status, reply, kind, bv, String::new());
    }
    // 解答手順どおりなのに時間内に証明できなかった: 解答手順の受け
    if let Some(r) = book_reply {
        return done(RespondStatus::Book, Some(r), kind, None, String::new());
    }
    let proven_none = r.status == VctStatus::NotFound && r.stats.unsure == 0;

    // 不正解の筋(または未決着): 攻め側の詰みが無くなる受けを探す
    b.play(m.index(), a);
    let after = Position::new(b.to_core(), attacker.other(), RuleSpec::Renju, PlayContext::FreePlay);
    let attacker_fives = five_points_all(&b, a);
    let mut cands: Vec<usize> = (0..225)
        .filter(|&i| b.is_empty(i))
        .filter(|&i| Coord::from_index(i).is_ok_and(|c| after.inspect(c) == Ok(MoveEffect::Continue)))
        .filter(|i| attacker_fives.is_empty() || attacker_fives.contains(i))
        .collect();
    // 受け側の五があれば打って終わり(ユーザーの手が四を止めていない場合は上で扱った)
    let (mx, my) = (m.x() as i32, m.y() as i32);
    let dist = |i: usize| {
        let (x, y) = ((i % 15) as i32, (i / 15) as i32);
        (x - mx).abs().max((y - my).abs())
    };
    // 脅しを弱める受けを先に、次に近い順
    let weak_deadline = Instant::now() + Duration::from_millis(300);
    let mut keyed: Vec<(bool, i32, usize)> = cands
        .drain(..)
        .map(|i| {
            let w = kind.is_some_and(|k| {
                Instant::now() < weak_deadline
                    && dist(i) <= 4
                    && reply_weakens_last(&after, Coord::from_index(i).unwrap(), m, k, weak_deadline, cancel.clone())
            });
            (!w, dist(i), i)
        })
        .collect();
    keyed.sort();
    // まず VCF で負ける受けを除く(速い)
    let mut vcf = Vcf::with_table(16);
    let mut survivors = Vec::new();
    for &(_, _, i) in &keyed {
        if Instant::now() >= deadline || cancel.load(Ordering::Relaxed) {
            break;
        }
        b.play(i, d);
        vcf.set_limits(deadline.min(Instant::now() + Duration::from_millis(50)), cancel.clone());
        let r = vcf.search(&mut b, a, 20_000);
        b.undo();
        if !r.is_found() {
            survivors.push(i);
        }
    }
    // 残りを順に VCT で調べ、詰みが見つからない受けを返す
    let mut fallback = survivors.first().copied();
    let budget_each = |n: usize| {
        let left = deadline.saturating_duration_since(Instant::now());
        (left / n.clamp(1, 8) as u32).max(Duration::from_millis(150))
    };
    let mut result = None;
    for (k, &i) in survivors.iter().enumerate() {
        if Instant::now() >= deadline || cancel.load(Ordering::Relaxed) {
            break;
        }
        b.play(i, d);
        let next = Position::new(b.to_core(), attacker, RuleSpec::Renju, PlayContext::FreePlay);
        b.undo();
        let o = SolveOptions {
            time_limit: budget_each(survivors.len() - k),
            tt_entries_log2: 18,
            max_attacker_moves: opt.max_attacker_moves,
            ..Default::default()
        };
        let r = solve_vct(&next, attacker, &o, cancel.clone());
        match r.status {
            VctStatus::NotFound if r.stats.unsure == 0 => {
                result = Some(i);
                break;
            }
            VctStatus::Proven => {
                if fallback == Some(i) {
                    fallback = None;
                }
            }
            _ => {
                if fallback.is_none() {
                    fallback = Some(i);
                }
            }
        }
    }
    let c = |i: usize| Coord::from_index(i).ok();
    match result {
        Some(i) => done(RespondStatus::Refuted, c(i), kind, None, String::new()),
        None => {
            b.undo();
            let reply = fallback.and_then(c).or_else(|| any_block(&mut b, m, a, d));
            let detail = if proven_none { "詰みなしと判定したが受けを確定できず".into() } else { String::new() };
            done(RespondStatus::Unknown, reply, kind, None, detail)
        }
    }
}

/// どうしても決まらないときの受け: 攻め側の五の点、なければユーザーの手の隣の空点。
fn any_block(b: &mut Board, m: Coord, a: Color, _d: Color) -> Option<Coord> {
    b.play(m.index(), a);
    let fives = five_points_all(b, a);
    b.undo();
    if let Some(&p) = fives.first() {
        return Coord::from_index(p).ok();
    }
    let (mx, my) = (m.x() as i32, m.y() as i32);
    for r in 1..15 {
        for dy in -r..=r {
            for dx in -r..=r {
                let (x, y) = (mx + dx, my + dy);
                if (0..15).contains(&x) && (0..15).contains(&y) {
                    let i = (y * 15 + x) as usize;
                    if i != m.index() && b.is_empty(i) {
                        return Coord::from_index(i).ok();
                    }
                }
            }
        }
    }
    None
}


#[cfg(test)]
mod tests {
    use super::*;

    fn pos_of(moves: &[&str]) -> Position {
        let mut board = Board::new();
        for (i, l) in moves.iter().enumerate() {
            let col = if i % 2 == 0 { Color::Black } else { Color::White };
            board.play(Coord::parse_label(l).unwrap().index(), col);
        }
        let side = if moves.len() % 2 == 0 { Stone::Black } else { Stone::White };
        Position::new(board.to_core(), side, RuleSpec::Renju, PlayContext::FreePlay)
    }

    #[test]
    fn follows_book_and_rejects_non_threats() {
        let pos = pos_of(&["H8", "H9", "I8", "G8", "I10", "J9"]);
        let opt = SolveOptions {
            time_limit: Duration::from_secs(20),
            tt_entries_log2: 20,
            ..Default::default()
        };
        let no = || Arc::new(AtomicBool::new(false));
        let r = solve_vct(&pos, Stone::Black, &opt, no());
        let sol: Vec<Coord> = r.main_line.iter().map(|m| m.0).collect();
        let ro = RespondOptions::default();
        // 解答手順どおり
        let x = respond(&pos, Stone::Black, &sol, &sol[..1], &ro, no());
        assert_eq!(x.status, RespondStatus::Book);
        assert_eq!(x.reply, Some(sol[1]));
        // 遠くの脅しでない手
        let far = Coord::parse_label("A1").unwrap();
        let x = respond(&pos, Stone::Black, &sol, &[far], &ro, no());
        assert_eq!(x.status, RespondStatus::NotThreat);
        // 最後の五
        let x = respond(&pos, Stone::Black, &sol, &sol, &ro, no());
        assert_eq!(x.status, RespondStatus::Five);
    }

    /// 受け側に活三があり、攻め側が四を打たない(三を打つ)なら、受け側は四にして勝ちに行く。
    #[test]
    fn defender_makes_four_from_its_open_three() {
        let pos = pos_of(&["H8", "C12", "I8", "D12", "A1", "E12"]);
        let no = || Arc::new(AtomicBool::new(false));
        let ro = RespondOptions { min_think: Duration::ZERO, ..Default::default() };
        let three = Coord::parse_label("J8").unwrap();
        let x = respond(&pos, Stone::Black, &[], &[three], &ro, no());
        assert_eq!(x.status, RespondStatus::Refuted);
        let r = x.reply.map(|c| c.label());
        assert!(matches!(r.as_deref(), Some("B12") | Some("F12")), "{r:?}");
    }
}

#[cfg(test)]
mod forced_tests {
    use super::*;

    /// 解答手順の外の四には、探索せず止め点を返す。
    #[test]
    fn blocks_an_off_book_four_without_search() {
        let mut board = Board::new();
        for l in ["H8", "I8", "J8"] {
            board.play(Coord::parse_label(l).unwrap().index(), Color::Black);
        }
        for l in ["A1", "A3", "G8"] {
            board.play(Coord::parse_label(l).unwrap().index(), Color::White);
        }
        let pos = Position::new(board.to_core(), Stone::Black, RuleSpec::Renju, PlayContext::FreePlay);
        let k8 = Coord::parse_label("K8").unwrap();
        let x = respond(&pos, Stone::Black, &[], &[k8], &RespondOptions::default(), Arc::new(AtomicBool::new(false)));
        assert_eq!(x.status, RespondStatus::Forced);
        assert_eq!(x.reply, Some(Coord::parse_label("L8").unwrap()));
        assert!(x.elapsed < Duration::from_millis(200), "{:?}", x.elapsed);
    }
}

/// 問題局面 + `history` + 受け `reply` の局面で、攻め側に脅し(四・三・ミセ・フクミ)が1つもないか。
/// 受け側の四を止める手がある間は「ない」とはしない。判定できない手は脅しとみなす。
fn no_threat_left(start: &Position, attacker: Stone, history: &[Coord], reply: Coord) -> bool {
    let a: Color = attacker.into();
    let d = a.opp();
    let mut b = Board::from_core(start.board());
    for (k, c) in history.iter().chain(std::iter::once(&reply)).enumerate() {
        if !b.is_empty(c.index()) {
            return false;
        }
        b.play(c.index(), if k % 2 == 0 { a } else { d });
    }
    if !five_points_all(&b, d).is_empty() {
        return false;
    }
    let near = |b: &Board, i: usize| {
        let (x, y) = ((i % 15) as i32, (i / 15) as i32);
        (-2..=2).any(|dy: i32| {
            (-2..=2).any(|dx: i32| {
                let (nx, ny) = (x + dx, y + dy);
                (0..15).contains(&nx) && (0..15).contains(&ny) && !b.is_empty((ny * 15 + nx) as usize)
            })
        })
    };
    let mut vcf = Vcf::with_table(14);
    vcf.set_limits(Instant::now() + Duration::from_millis(1500), Arc::new(AtomicBool::new(false)));
    for i in 0..225 {
        if !b.is_empty(i) || !near(&b, i) {
            continue;
        }
        if a == Color::Black && crate::forbidden::core_forbidden(&b, i).is_some() {
            continue;
        }
        match crate::threat::classify(&mut b, a, i, &mut vcf, 20_000) {
            crate::threat::Classified::NotThreat => {}
            _ => return false,
        }
    }
    true
}
