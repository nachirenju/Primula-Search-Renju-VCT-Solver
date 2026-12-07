//! 手番側の合法な受けを、相手の VCF と VCT で調べる。

use crate::fasthash::FastMap;
use crate::vcf::{Vcf, VcfLine, VcfResult};
use crate::{solve_vct, AndProof, Board, OrProof, SolveOptions, ThreatKind, VctStatus};
use renju_core::{Coord, MoveEffect, Position, Stone};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PassThreat {
    Found,
    None,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReplyStatus {
    Safe,
    NotFound,
    VcfStopped,
    Lost { before_vcf: usize },
    Unknown,
}

pub struct DefenceReport {
    pub threat: PassThreat,
    pub replies: Vec<(Coord, ReplyStatus)>,
    pub cancelled: bool,
}

pub fn classify_last_attack(
    position: &Position,
    last: Coord,
    deadline: Instant,
    cancel: Arc<AtomicBool>,
) -> Option<ThreatKind> {
    let attacker = position.side_to_move().other();
    let mut cells = *position.board().cells();
    let stone = if attacker == Stone::Black { 1 } else { 2 };
    if cells[last.index()] != stone {
        return None;
    }
    cells[last.index()] = 0;
    let base = renju_core::Board::try_from_cells(&cells).ok()?;
    let mut board = Board::from_core(&base);
    let mut vcf = Vcf::with_table(14);
    vcf.set_limits(deadline, cancel);
    match crate::threat::classify(&mut board, attacker.into(), last.index(), &mut vcf, 20_000) {
        crate::threat::Classified::Threat(kind, _) => Some(kind),
        _ => None,
    }
}

fn threat_rank(kind: ThreatKind) -> u8 {
    match kind {
        ThreatKind::Four => 3,
        ThreatKind::OpenThree => 2,
        ThreatKind::Mise => 1,
        ThreatKind::Fukumi => 0,
    }
}

/// 受け `reply` が、直前の攻め `last`(種別 `kind`)の脅しを弱める・消すかを調べる。
/// 判定できない場合は false。
pub fn reply_weakens_last(
    position: &Position,
    reply: Coord,
    last: Coord,
    kind: ThreatKind,
    deadline: Instant,
    cancel: Arc<AtomicBool>,
) -> bool {
    if kind == ThreatKind::Four {
        return false;
    }
    let defender = position.side_to_move();
    let attacker = defender.other();
    let mut cells = *position.board().cells();
    let a = if attacker == Stone::Black { 1 } else { 2 };
    if cells[last.index()] != a || cells[reply.index()] != 0 {
        return false;
    }
    cells[last.index()] = 0;
    cells[reply.index()] = if defender == Stone::Black { 1 } else { 2 };
    let Ok(base) = renju_core::Board::try_from_cells(&cells) else {
        return false;
    };
    let mut board = Board::from_core(&base);
    // 三は、直前の石が開いた三を作っているか(THREE)で判定し、受けでそれが消えれば有効。
    let three = |b: &Board| crate::pattern::flags4(b, last.index(), attacker.into()).iter().any(|&f| f & crate::pattern::THREE != 0);
    let mut without = *position.board().cells();
    without[last.index()] = 0;
    let before = renju_core::Board::try_from_cells(&without)
        .map(|w| three(&Board::from_core(&w)))
        .unwrap_or(false);
    if before {
        return !three(&board);
    }
    let mut vcf = Vcf::with_table(12);
    vcf.set_limits(deadline, cancel);
    match crate::threat::classify(&mut board, attacker.into(), last.index(), &mut vcf, 20_000) {
        crate::threat::Classified::NotThreat => true,
        crate::threat::Classified::Threat(k, _) => threat_rank(k) < threat_rank(kind),
        crate::threat::Classified::Unknown => false,
    }
}

pub(crate) fn before_vcf(proof: &OrProof, memo: &mut FastMap<usize, (bool, usize)>) -> (bool, usize) {
    let OrProof::Move { kind, replies, .. } = proof else {
        return (true, 0);
    };
    let (children_pure, longest) = match replies {
        AndProof::Win(_) => (true, 0),
        AndProof::Replies(children) => {
            let key = Arc::as_ptr(children) as *const () as usize;
            if let Some(&value) = memo.get(&key) {
                value
            } else {
                let value = children.iter().fold((true, 0), |(pure, max), (_, child)| {
                    let (child_pure, length) = before_vcf(child, memo);
                    (pure && child_pure, max.max(length))
                });
                memo.insert(key, value);
                value
            }
        }
    };
    let pure = *kind == ThreatKind::Four && children_pure;
    (pure, if pure { 0 } else { 1 + longest })
}

/// どの受けも攻め側の VCF で負ける局面(受け側の手番)で、いちばん粘る受けを選ぶ。
/// 攻め側の四(五の点)があればその止め、なければ攻め側の VCF の筋の点(止める点)を先に、
/// 次に盤の石の近くを調べ、攻め側の最短 VCF が最も長くなる受けを返す(受け側の四ノビは、他に候補が無いときだけ)。
/// VCF が見つからない受けは手順を付けられないので選ばない。`limit` で時間を区切る。
pub fn best_resistance(b: &mut Board, attacker: Stone, limit: Duration) -> Option<(Coord, VcfLine)> {
    let deadline = Instant::now() + limit;
    let a: crate::Color = attacker.into();
    let d = a.opp();
    let defender = attacker.other();
    let position = Position::new(b.to_core(), defender, renju_core::RuleSpec::Renju, renju_core::PlayContext::FreePlay);
    let legal = |i: usize| Coord::from_index(i).is_ok_and(|c| position.inspect(c) == Ok(MoveEffect::Continue));
    let fives = crate::vcf::five_points_all(b, a);
    let mut cands: Vec<usize> = Vec::new();
    let push = |cands: &mut Vec<usize>, b: &Board, i: usize| {
        if b.is_empty(i) && !cands.contains(&i) && legal(i) {
            cands.push(i);
        }
    };
    if !fives.is_empty() {
        for &p in &fives {
            push(&mut cands, b, p);
        }
    } else {
        let mut vcf = Vcf::with_table(16);
        vcf.set_limits(Instant::now() + limit / 4, Arc::new(AtomicBool::new(false)));
        if let VcfResult::Found(line) = vcf.search(b, a, 2_000_000) {
            for p in line.relevant_points() {
                push(&mut cands, b, p);
            }
        }
        // 石の近く(2路以内)
        for i in 0..225 {
            if b.is_empty(i) {
                let (x, y) = ((i % 15) as i32, (i / 15) as i32);
                let near = (-2..=2).any(|dy: i32| {
                    (-2..=2).any(|dx: i32| {
                        let (nx, ny) = (x + dx, y + dy);
                        (0..15).contains(&nx) && (0..15).contains(&ny) && !b.is_empty((ny * 15 + nx) as usize)
                    })
                });
                if near {
                    push(&mut cands, b, i);
                }
            }
        }
    }
    let four_before = crate::vcf::five_points_all(b, d).len();
    let mut best: Option<(bool, usize, usize, VcfLine)> = None; // (四ノビでない, 攻め側の手数, 点, 手順)
    for i in cands {
        if Instant::now() >= deadline && best.is_some() {
            break;
        }
        b.play(i, d);
        let not_four = crate::vcf::five_points_all(b, d).len() <= four_before;
        let mut vcf = Vcf::with_table(14);
        vcf.set_limits(deadline.max(Instant::now() + Duration::from_millis(30)), Arc::new(AtomicBool::new(false)));
        let r = vcf.shortest(b, a, 300_000, 40);
        let r = match r {
            VcfResult::Found(l) => Some(l),
            // 最短が時間内に決まらなければ普通の VCF。見つからない受けは手順を付けられないので候補から外す
            _ => match vcf.search(b, a, 300_000) {
                VcfResult::Found(l) => Some(l),
                _ => None,
            },
        };
        b.undo();
        if let Some(l) = r {
            let key = (not_four, l.attacker_moves());
            if best.as_ref().is_none_or(|(nf, n, _, _)| key > (*nf, *n)) {
                best = Some((not_four, l.attacker_moves(), i, l));
            }
        }
    }
    best.map(|(_, _, p, l)| (Coord::from_index(p).unwrap(), l))
}

/// 攻め側の脅し(三・四・ミセ・フクミ)のあとの受け `reply` が、脅しを止めていないか(受け側の手番の局面 `b`)。
///
/// 止めていない = `reply` のあとも攻め側の最短 VCF が、受けずに攻め側がもう一手打てた場合(脅しそのもの)より長くならず、
/// しかも VCF を無くすか、より長くする別の受けがある。そのときはその受けを返す(手順の致命的な誤り)。
/// 打てない点も誤り。受け側の四(反撃)は止めとみなす。どの受けでも同じなら None(登録した手順のままでよい)。
pub fn threat_not_stopped(b: &mut Board, attacker: Stone, reply: Coord, limit: Duration) -> Option<Coord> {
    let t0 = Instant::now();
    let a: crate::Color = attacker.into();
    let d = a.opp();
    let defender = attacker.other();
    let position = Position::new(b.to_core(), defender, renju_core::RuleSpec::Renju, renju_core::PlayContext::FreePlay);
    let legal = |i: usize| Coord::from_index(i).is_ok_and(|c| position.inspect(c) == Ok(MoveEffect::Continue));
    let no_cancel = || Arc::new(AtomicBool::new(false));
    // 攻め側の最短 VCF の手数(見つからなければ None)
    let vcf_len = |b: &mut Board, ms: u64| -> Option<usize> {
        let mut vcf = Vcf::with_table(14);
        vcf.set_limits(Instant::now() + Duration::from_millis(ms), no_cancel());
        match vcf.shortest(b, a, 300_000, 40) {
            VcfResult::Found(l) => Some(l.attacker_moves()),
            _ => match vcf.search(b, a, 300_000) {
                VcfResult::Found(l) => Some(l.attacker_moves()),
                _ => None,
            },
        }
    };
    let fallback = || {
        let mut bb = b.clone();
        best_resistance(&mut bb, attacker, limit).map(|(c, _)| c)
    };
    if !b.is_empty(reply.index()) || !legal(reply.index()) {
        return fallback().or_else(|| (0..225).find(|&i| b.is_empty(i) && legal(i)).and_then(|i| Coord::from_index(i).ok()));
    }
    let fives = crate::vcf::five_points_all(b, a);
    if !fives.is_empty() {
        // 四を止めていない
        return (!fives.contains(&reply.index()))
            .then(|| fives.iter().copied().find(|&i| legal(i)).and_then(|i| Coord::from_index(i).ok()))
            .flatten();
    }
    let four_before = crate::vcf::five_points_all(b, d).len();
    b.play(reply.index(), d);
    let counter_four = crate::vcf::five_points_all(b, d).len() > four_before;
    let after_reply = if counter_four { None } else { vcf_len(b, 300) };
    b.undo();
    // 受けのあとに VCF が無い(止めた)、または受け側の四
    let l_reply = after_reply?;
    // 脅しそのもの: 受けずに攻め側が続けて打てたときの VCF の筋
    let mut vcf = Vcf::with_table(16);
    vcf.set_limits(Instant::now() + Duration::from_millis(300), no_cancel());
    let VcfResult::Found(pass) = vcf.shortest(b, a, 500_000, 40) else {
        return None;
    };
    if l_reply > pass.attacker_moves() {
        return None; // 遅らせてはいる
    }
    // 脅しの VCF の筋に打った受け(止めに行っている)は、VCF そのものを無くす受けがあるときだけ誤りとする
    let on_line = pass.relevant_points().contains(&reply.index());
    // 止めていない: もっと良い受けがあるか(VCF が無くなる受けを優先、なければ VCF が長くなる受け)
    let mut cands: Vec<usize> = Vec::new();
    for p in pass.relevant_points() {
        if b.is_empty(p) && legal(p) && !cands.contains(&p) {
            cands.push(p);
        }
    }
    for i in 0..225 {
        if b.is_empty(i) && legal(i) && !cands.contains(&i) {
            let (x, y) = ((i % 15) as i32, (i / 15) as i32);
            let near = (-2..=2).any(|dy: i32| (-2..=2).any(|dx: i32| {
                let (nx, ny) = (x + dx, y + dy);
                (0..15).contains(&nx) && (0..15).contains(&ny) && !b.is_empty((ny * 15 + nx) as usize)
            }));
            if near {
                cands.push(i);
            }
        }
    }
    let mut better: Option<(usize, usize)> = None; // (攻め側の手数, 点)
    for i in cands {
        if i == reply.index() {
            continue;
        }
        if t0.elapsed() >= limit {
            break;
        }
        b.play(i, d);
        let four = crate::vcf::five_points_all(b, d).len() > four_before;
        let mut l = if four { Some(0) } else { vcf_len(b, 150) };
        if l.is_none() {
            // 時間切れで見落としただけかもしれないので、長めに読み直す
            l = vcf_len(b, 600);
        }
        b.undo();
        match l {
            // 四ノビでない受けで VCF が無くなる: 止める手がある
            None => return Coord::from_index(i).ok(),
            Some(n) if !on_line && n > l_reply && better.is_none_or(|(m, _)| n > m) => better = Some((n, i)),
            _ => {}
        }
    }
    better.and_then(|(_, i)| Coord::from_index(i).ok())
}

/// 受け側の手番で、攻め側の四(五の点)を受け側が止められない(止め点がどれも黒の禁手)か。
/// 受け側に五の点があるときは受け側が先に五を打てるので false。
pub fn unstoppable_four(pos: &Position, attacker: Stone) -> bool {
    if pos.side_to_move() != attacker.other() {
        return false;
    }
    let b = Board::from_core(pos.board());
    let a: crate::Color = attacker.into();
    let fives = crate::vcf::five_points_all(&b, a);
    !fives.is_empty()
        && crate::vcf::five_points_all(&b, a.opp()).is_empty()
        && fives.iter().all(|&i| Coord::from_index(i).is_ok_and(|c| pos.inspect(c).is_err()))
}

/// 手順の中の「黒(受け側)が禁手で四を止める手」を直す(`start` は手順の初手の前の局面)。
/// 攻め側の五の点が他にもあり、そこが打てるなら止め点を入れ替える(次の攻め側の手が残った点の五になる)。
/// 打てる止め点が無ければ、黒は止められないので、その手の前で手順を終える。
pub fn fix_forbidden_blocks(start: &Board, attacker: Stone, line: &mut Vec<(Coord, Stone, Option<ThreatKind>)>) {
    let a: crate::Color = attacker.into();
    let d = a.opp();
    if d != crate::Color::Black {
        return;
    }
    let mut b = start.clone();
    let mut i = 0;
    while i < line.len() {
        let (c, s, _) = line[i];
        if s != attacker && b.is_empty(c.index()) && crate::forbidden::core_forbidden(&b, c.index()).is_some() {
            let fives = crate::vcf::five_points_all(&b, a);
            if !fives.contains(&c.index()) {
                return; // 四の止めではない(探索の手順としてはありえない)。手を加えない
            }
            let alt = fives
                .iter()
                .copied()
                .find(|&p| p != c.index() && b.is_empty(p) && crate::forbidden::core_forbidden(&b, p).is_none());
            match alt {
                Some(p) => {
                    let p = Coord::from_index(p).unwrap();
                    line[i].0 = p;
                    // 次の攻め側の手が入れ替えた点の五なら、禁手の点(攻め側は打てる)に五を打つ
                    if let Some(next) = line.get_mut(i + 1) {
                        if next.0 == p {
                            next.0 = c;
                        }
                    }
                }
                None => {
                    line.truncate(i);
                    return;
                }
            }
        }
        let (c, s, _) = line[i];
        if !b.is_empty(c.index()) {
            return;
        }
        b.play(c.index(), if s == attacker { a } else { d });
        i += 1;
    }
}

pub(crate) fn implicit_reply(b: &mut Board, attacker: Stone) -> Option<(Coord, VcfLine)> {
    let defender = attacker.other();
    let position = Position::new(
        b.to_core(),
        defender,
        renju_core::RuleSpec::Renju,
        renju_core::PlayContext::FreePlay,
    );
    let mut vcf = Vcf::with_table(14);
    let deadline = Instant::now() + Duration::from_millis(200);
    vcf.set_limits(deadline, Arc::new(AtomicBool::new(false)));
    for i in 0..225 {
        if Instant::now() >= deadline {
            break;
        }
        let c = Coord::from_index(i).unwrap();
        if position.inspect(c) != Ok(MoveEffect::Continue) {
            continue;
        }
        b.play(i, defender.into());
        let result = vcf.search(b, attacker.into(), 2_000_000);
        b.undo();
        if let VcfResult::Found(line) = result {
            return Some((c, line));
        }
    }
    None
}

pub fn search(position: &Position, limit: Duration, cancel: Arc<AtomicBool>) -> DefenceReport {
    let deadline = Instant::now() + limit;
    let stopped = || cancel.load(Ordering::Relaxed) || Instant::now() >= deadline;
    let defender = position.side_to_move();
    let attacker = defender.other();
    let mut board = Board::from_core(position.board());
    let mut vcf = Vcf::with_table(16);
    vcf.set_limits(deadline, cancel.clone());
    let mut report = DefenceReport {
        threat: PassThreat::Unknown,
        replies: Vec::new(),
        cancelled: false,
    };
    let pass = match vcf.search(&mut board, attacker.into(), u64::MAX) {
        VcfResult::Found(line)
            if crate::verify::replay_vcf(position.board(), attacker, &line).is_ok() =>
        {
            report.threat = PassThreat::Found;
            line
        }
        other => {
            if other == VcfResult::NotFound {
                report.threat = PassThreat::None;
            }
            report.cancelled = cancel.load(Ordering::Relaxed);
            return report;
        }
    };
    for i in 0..225 {
        let c = Coord::from_index(i).unwrap();
        let Ok(effect) = position.inspect(c) else {
            continue;
        };
        let status = if effect == MoveEffect::Continue {
            ReplyStatus::Unknown
        } else {
            ReplyStatus::Safe
        };
        report.replies.push((c, status));
    }
    // 既知の VCF が通る受けを先に除外し、残りに VCT の予算を配る。
    for (c, status) in &mut report.replies {
        if stopped() {
            break;
        }
        if *status != ReplyStatus::Unknown {
            continue;
        }
        board.play(c.index(), defender.into());
        let result = if let Some(line) = vcf.follow_line_trace(&mut board, attacker.into(), &pass) {
            VcfResult::Found(line)
        } else {
            vcf.search(&mut board, attacker.into(), 2_000)
        };
        match result {
            VcfResult::Found(line)
                if crate::verify::replay_vcf(&board.to_core(), attacker, &line).is_ok() =>
            {
                *status = ReplyStatus::Lost { before_vcf: 0 };
            }
            VcfResult::NotFound => *status = ReplyStatus::VcfStopped,
            _ => {}
        }
        board.undo();
    }
    let mut slice = Duration::from_millis(125);
    while !stopped()
        && report
            .replies
            .iter()
            .any(|(_, s)| matches!(s, ReplyStatus::Unknown | ReplyStatus::VcfStopped))
    {
        for (c, status) in &mut report.replies {
            if stopped() {
                break;
            }
            if !matches!(status, ReplyStatus::Unknown | ReplyStatus::VcfStopped) {
                continue;
            }
            board.play(c.index(), defender.into());
            if *status == ReplyStatus::Unknown {
                match vcf.search(&mut board, attacker.into(), 20_000) {
                    VcfResult::NotFound => *status = ReplyStatus::VcfStopped,
                    VcfResult::Found(line)
                        if crate::verify::replay_vcf(&board.to_core(), attacker, &line).is_ok() =>
                    {
                        *status = ReplyStatus::Lost { before_vcf: 0 };
                        board.undo();
                        continue;
                    }
                    _ => {}
                }
            }
            let next = Position::new(
                board.to_core(),
                attacker,
                position.rules(),
                position.context(),
            );
            board.undo();
            let options = SolveOptions {
                time_limit: slice.min(deadline.saturating_duration_since(Instant::now())),
                tt_entries_log2: 18,
                ..SolveOptions::default()
            };
            let result = solve_vct(&next, attacker, &options, cancel.clone());
            *status = match (result.status, result.proof.as_ref()) {
                (VctStatus::Proven, Some(proof)) => ReplyStatus::Lost {
                    before_vcf: before_vcf(proof, &mut FastMap::default()).1,
                },
                (VctStatus::NotFound, _) => ReplyStatus::NotFound,
                _ => *status,
            };
        }
        slice = slice.saturating_mul(4).min(limit);
    }
    report.cancelled = cancel.load(Ordering::Relaxed);
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn open_four(attacker: Stone) -> Position {
        let mut board = Board::new();
        for name in ["H8", "I8", "J8", "K8"] {
            board.play(Coord::parse_label(name).unwrap().index(), attacker.into());
        }
        Position::new(
            board.to_core(),
            attacker.other(),
            renju_core::RuleSpec::Renju,
            renju_core::PlayContext::FreePlay,
        )
    }

    #[test]
    fn recognises_the_opponents_pass_vcf_from_either_side() {
        for attacker in [Stone::Black, Stone::White] {
            let report = search(
                &open_four(attacker),
                Duration::from_secs(5),
                Arc::new(AtomicBool::new(false)),
            );
            assert!(report.threat == PassThreat::Found);
            assert!(!report.replies.is_empty());
            assert!(report
                .replies
                .iter()
                .all(|(_, status)| *status == ReplyStatus::Lost { before_vcf: 0 }));
        }
    }

    #[test]
    fn only_blocking_reply_can_escape_a_one_ended_four() {
        let pos = open_four(Stone::White);
        let mut board = Board::from_core(pos.board());
        board.play(
            Coord::parse_label("G8").unwrap().index(),
            Stone::Black.into(),
        );
        let pos = Position::new(board.to_core(), Stone::Black, pos.rules(), pos.context());
        let report = search(
            &pos,
            Duration::from_secs(5),
            Arc::new(AtomicBool::new(false)),
        );
        assert!(report.threat == PassThreat::Found);
        let escapes: Vec<_> = report
            .replies
            .iter()
            .filter(|(_, s)| *s == ReplyStatus::NotFound)
            .map(|(coord, _)| *coord)
            .collect();
        assert_eq!(escapes, [Coord::parse_label("L8").unwrap()]);
    }

    #[test]
    fn defence_rank_counts_attacks_before_entering_vcf() {
        use crate::vcf::Finish;
        let leaf = OrProof::Vcf(VcfLine {
            moves: vec![5, 6, 7, 8],
            finish: Finish::Five(9),
        });
        let attack = |kind, child| OrProof::Move {
            mv: 1,
            kind,
            replies: AndProof::Replies(vec![(2, child)].into()),
        };
        let pure = attack(ThreatKind::Four, leaf);
        assert_eq!(before_vcf(&pure, &mut FastMap::default()), (true, 0));
        let longer = attack(ThreatKind::Four, attack(ThreatKind::OpenThree, pure));
        assert_eq!(before_vcf(&longer, &mut FastMap::default()), (false, 2));
    }
}

#[cfg(test)]
mod stop_tests {
    use super::*;
    use crate::Color;

    fn board(moves: &str) -> (Board, Stone) {
        let mut b = Board::new();
        let ms: Vec<&str> = moves.split_whitespace().collect();
        for (i, m) in ms.iter().enumerate() {
            b.play(Coord::parse_label(m).unwrap().index(), if i % 2 == 0 { Color::Black } else { Color::White });
        }
        (b, if ms.len() % 2 == 0 { Stone::Black } else { Stone::White }.other())
    }

    fn vcf_len(b: &mut Board, a: Color) -> Option<usize> {
        let mut v = Vcf::with_table(14);
        v.set_limits(Instant::now() + Duration::from_millis(3000), Arc::new(AtomicBool::new(false)));
        match v.shortest(b, a, 3_000_000, 40) {
            VcfResult::Found(l) => Some(l.attacker_moves()),
            _ => None,
        }
    }

    /// 調べるとき: STOP_MOVES="H8 H9 …" STOP_REPLY=D10 cargo test -p vct-engine --lib --release stop_debug -- --ignored --nocapture
    #[test]
    #[ignore]
    fn stop_debug() {
        let (mut b, attacker) = board(&std::env::var("STOP_MOVES").unwrap());
        let reply = Coord::parse_label(&std::env::var("STOP_REPLY").unwrap()).unwrap();
        let a: Color = attacker.into();
        println!("attacker {attacker:?} pass {:?}", vcf_len(&mut b, a));
        b.play(reply.index(), a.opp());
        println!("after {} {:?}", reply.label(), vcf_len(&mut b, a));
        b.undo();
        let r = threat_not_stopped(&mut b, attacker, reply, Duration::from_millis(1000));
        println!("better {:?}", r.map(|c| c.label()));
        if let Some(c) = r {
            b.play(c.index(), a.opp());
            println!("after {} {:?}", c.label(), vcf_len(&mut b, a));
        }
    }
}
