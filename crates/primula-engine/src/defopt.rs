//! 受け側の最適化。VCT が検証済みの証明木から、受け側の手を次の規則で選び直した解答手順を作る。
//!
//! ① 攻め側が VCF(四だけの連続)を始めるまでの攻め側の手数が最も長くなる受けを選ぶ。
//!    手数は証明木の部分木で測り、時間があれば部分木を最短化して(攻め側の最善に合わせて)測り直す。
//! ② 受け側の四ノビのうち、攻め側の攻め筋を邪魔しない四は使わない。
//!    邪魔しない四 = 四ノビ→止めの後も攻め側の脅しが続き、止めの1手を除くと
//!    四を使わない最長の受けより長くならない四(手数を水増しするだけの四)。
//! ③ ①が同じ受けの中では、次の攻め側の手がなるべく唯一になる(余詰の少ない)受けを選ぶ。
//!    ただし①が同じなら四ノビでない受けを先にする(四ノビは手数が伸びるときだけ使う)。
//!
//! 受けが証明木に無い(どの受けも攻め側の VCF で負ける)ところでは、攻め側の最短 VCF が最も長くなる受けを選ぶ。
//! 時間は `DefOptOptions::time_limit` で1問あたりに区切る。時間が尽きたら、残りは証明木の手数だけで選ぶ。

use crate::alternatives::{find_alternatives, AltOptions};
use crate::board::{Board, Color};
use crate::defence::before_vcf;
use crate::fasthash::FastMap;
use crate::minimize::{minimize, MinimizeOptions};
use crate::proof::{AndProof, OrProof};
use crate::vcf::{five_points_all, Vcf, VcfLine, VcfResult};
use crate::{SolveOptions, Stats, ThreatKind, VctResult, VctStatus};
use renju_core::{Coord, MoveEffect, PlayContext, Position, RuleSpec, Stone};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

pub type Line = Vec<(Coord, Stone, Option<ThreatKind>)>;

/// 受け側の最適化の指定。
#[derive(Clone, Debug)]
pub struct DefOptOptions {
    /// 1問あたりの持ち時間。
    pub time_limit: Duration,
    /// 部分木の最短化と余詰の数え上げで攻め側(OR節点)の枝刈りを使う。
    pub prune: bool,
    /// 最初の受けだけ選んで終わる(持ち時間を全部その受けに使う)。受け役が使う。
    pub first_only: bool,
}

impl Default for DefOptOptions {
    fn default() -> Self {
        DefOptOptions {
            time_limit: Duration::from_secs(20),
            prune: false,
            first_only: false,
        }
    }
}

/// 受けの候補1つの評価。
#[derive(Clone, Debug)]
pub struct DefCandidate {
    pub mv: Coord,
    /// ① 攻め側が VCF に入るまでの手数(最も粘ったとき)
    pub before_vcf: usize,
    /// 攻め側の全手数(VCF を含む、最も粘ったとき)
    pub depth: usize,
    /// 受け側の四ノビ
    pub four: bool,
    /// ② 攻め筋を邪魔しない四ノビ(使わない)
    pub idle_four: bool,
    /// 四ノビ→止めの後も攻め側の脅しが続く(②の判定に使う)
    pub keeps_threat: bool,
    /// 部分木を最短化して測り直した
    pub refined: bool,
    /// ③ 次の攻め側の手の余詰の数(調べたときだけ)
    pub alternatives: Option<usize>,
    /// ③ を調べたとき決着しなかった攻め手の数
    pub alt_unresolved: usize,
    /// この受けへの攻め側の次の手
    pub answer: Option<Coord>,
}

/// 受け側の手番1つ。
#[derive(Clone, Debug)]
pub struct DefStep {
    /// 解答手順の何手目か(0 から)
    pub index: usize,
    pub chosen: Coord,
    /// 元の解答手順の同じ手(そこまでの手順が元と同じときだけ)
    pub original: Option<Coord>,
    /// 証明木に無い受け(攻め側の VCF で負ける受けの中から選んだ)
    pub implicit: bool,
    pub candidates: Vec<DefCandidate>,
}

#[derive(Clone, Debug)]
pub struct DefOptResult {
    pub line: Line,
    pub steps: Vec<DefStep>,
    /// 元の手順・最適化後の手順で、攻め側が VCF に入るまでの手数
    pub before_vcf_original: usize,
    pub before_vcf_optimized: usize,
    pub depth_original: usize,
    pub depth_optimized: usize,
    pub changed: bool,
    pub elapsed: Duration,
    /// 時間切れで途中から証明木の手数だけで選んだ
    pub timed_out: bool,
    pub cancelled: bool,
}

/// 手順で、攻め側が VCF に入るまでの手数(最後の四以外の攻め手までの攻め側の手数)。
pub fn line_before_vcf(line: &[(Coord, Stone, Option<ThreatKind>)], attacker: Stone) -> usize {
    let mut n = 0;
    let mut last = 0;
    for (_, s, k) in line {
        if *s != attacker {
            continue;
        }
        n += 1;
        if k.is_some_and(|k| k != ThreatKind::Four) {
            last = n;
        }
    }
    last
}

fn attacker_count(line: &[(Coord, Stone, Option<ThreatKind>)], attacker: Stone) -> usize {
    line.iter().filter(|(_, s, _)| *s == attacker).count()
}

struct Cand {
    info: DefCandidate,
    sub: OrProof,
}

struct Ctx {
    attacker: Stone,
    a: Color,
    d: Color,
    opt: SolveOptions,
    deadline: Instant,
    cancel: Arc<AtomicBool>,
    vcf: Vcf,
}

impl Ctx {
    fn stopped(&self) -> bool {
        self.cancel.load(Ordering::Relaxed) || Instant::now() >= self.deadline
    }
    fn left(&self) -> Duration {
        self.deadline.saturating_duration_since(Instant::now())
    }
    fn position(&self, b: &Board, side: Stone) -> Position {
        Position::new(b.to_core(), side, RuleSpec::Renju, PlayContext::FreePlay)
    }
    /// 攻め側の VCF(防御側が手番を渡したとき)があるか。判定できなければ None。
    fn pass_vcf(&mut self, b: &mut Board) -> Option<bool> {
        self.vcf.set_limits(
            Instant::now() + Duration::from_millis(400),
            Arc::new(AtomicBool::new(false)),
        );
        match self.vcf.search(b, self.a, 200_000) {
            VcfResult::Found(_) => Some(true),
            VcfResult::NotFound => Some(false),
            _ => None,
        }
    }

    /// 受け側が手を渡したときの攻め側の VCF の筋の点(打つ点と五の点)。この点に打つ受けは攻め筋を邪魔する。
    /// VCF が見つからなければ空。
    fn threat_zone(&mut self, b: &mut Board) -> Vec<usize> {
        self.vcf.set_limits(Instant::now() + Duration::from_millis(400), Arc::new(AtomicBool::new(false)));
        match self.vcf.search(b, self.a, 200_000) {
            VcfResult::Found(l) => l.relevant_points(),
            _ => Vec::new(),
        }
    }

    /// 受け dd(盤には未着手)が四ノビか、攻め筋を邪魔しない四ノビかを調べる。
    /// 邪魔しない四 = 止めの後も攻め側の脅しが続き、四ノビの点も止め点も攻め側の VCF の筋(zone)に無い四。
    /// トビ三の中止めのように、四ノビが攻め筋を止めている受けは邪魔しない四にしない。
    fn four_info(&mut self, b: &mut Board, dd: usize, sub: &OrProof, zone: &[usize]) -> (bool, bool) {
        let before = five_points_all(b, self.d).len();
        b.play(dd, self.d);
        let after = five_points_all(b, self.d);
        let four = after.len() > before;
        let mut idle = false;
        if four {
            // 止め点: 四ノビでできた五の点。証明木の攻め側の手がそれなら、止めた後も脅しが続くか見る
            let block = match sub {
                OrProof::Move { mv, .. } if after.contains(mv) => Some(*mv),
                _ => after.first().copied(),
            };
            if let Some(p) = block.filter(|&p| b.is_empty(p)) {
                if !zone.contains(&dd) && !zone.contains(&p) {
                    b.play(p, self.a);
                    idle = self.pass_vcf(b) == Some(true);
                    b.undo();
                }
            }
        }
        b.undo();
        (four, idle)
    }

    /// 受け dd の後の部分木を最短化して測り直す。
    fn refine(&mut self, b: &mut Board, c: &mut Cand, slice: Duration) {
        c.info.refined = true;
        if matches!(c.sub, OrProof::Vcf(_)) || slice < Duration::from_millis(150) {
            return;
        }
        b.play(c.info.mv.index(), self.d);
        let pos = self.position(b, self.attacker);
        b.undo();
        let res = VctResult {
            status: VctStatus::Proven,
            attacker: self.attacker,
            main_line: vec![],
            proof: Some(c.sub.clone()),
            stats: Stats::default(),
            verify_error: None,
            strategy: "",
            minimize: None,
        };
        let o = SolveOptions {
            time_limit: Duration::ZERO,
            ..self.opt.clone()
        };
        let mo = MinimizeOptions {
            extra_time: slice.min(self.left()),
            threads: None,
        };
        let r = minimize(&pos, self.attacker, res, &o, &mo, self.cancel.clone());
        if let (VctStatus::Proven, Some(p)) = (r.status, r.proof) {
            set_metrics(c, b, self.a, p);
        }
    }

    /// ③ 受けの後の攻め側の次の手の余詰を数える。
    fn count_alternatives(&mut self, b: &mut Board, c: &mut Cand, slice: Duration) {
        let OrProof::Move { mv, .. } = &c.sub else {
            // VCF の局面: VCF は余詰に数えない
            c.info.alternatives = Some(0);
            return;
        };
        b.play(c.info.mv.index(), self.d);
        let pos = self.position(b, self.attacker);
        b.undo();
        let ao = AltOptions {
            time_limit: slice.min(self.left()),
            first_slice: (slice / 4).clamp(Duration::from_millis(100), Duration::from_millis(500)),
            threads: None,
        };
        let s = find_alternatives(
            &pos,
            self.attacker,
            &[*mv],
            &self.opt,
            &ao,
            self.cancel.clone(),
            |_| {},
            |_| {},
        );
        if s.vcf_position {
            c.info.alternatives = Some(0);
            return;
        }
        c.info.alternatives = Some(s.found.len());
        c.info.alt_unresolved = s.unresolved.len();
    }

    /// 攻め側の手番の局面 `b` で、攻め側の勝てる四の打ち方の数(四を打ち、受けが止めたあとも VCF がある、
    /// または止められない四)。数え切れなかった分は多めに数える。
    fn winning_fours(&mut self, b: &mut Board, until: Instant) -> usize {
        let fives_before = five_points_all(b, self.a).len();
        let pos = self.position(b, self.attacker);
        let mut n = 0;
        for p in 0..225 {
            if !b.is_empty(p) {
                continue;
            }
            if Instant::now() >= until || self.cancel.load(Ordering::Relaxed) {
                return n + 100;
            }
            if !Coord::from_index(p).is_ok_and(|c| pos.inspect(c) == Ok(MoveEffect::Continue)) {
                continue;
            }
            b.play(p, self.a);
            let fives = five_points_all(b, self.a);
            if fives.len() > fives_before {
                let after = self.position(b, self.attacker.other());
                let blocks: Vec<usize> = fives
                    .iter()
                    .copied()
                    .filter(|&f| Coord::from_index(f).is_ok_and(|c| after.inspect(c) == Ok(MoveEffect::Continue)))
                    .collect();
                if fives.len() >= 2 || blocks.is_empty() {
                    n += 1; // 四四・止め点が禁手: そのまま勝ち
                } else {
                    b.play(blocks[0], self.d);
                    self.vcf.set_limits(until.min(Instant::now() + Duration::from_millis(60)), self.cancel.clone());
                    match self.vcf.search(b, self.a, 20_000) {
                        VcfResult::NotFound => {}
                        _ => n += 1, // 見つかった、または決着しない(勝ち筋として数える)
                    }
                    b.undo();
                }
            }
            b.undo();
        }
        n
    }

    /// 証明木に無い受け(どれも攻め側の VCF で負ける)の中から、攻め側の最短 VCF が最も長くなる受けを選ぶ。
    /// 受け側の四ノビと `exclude` の手は選ばない。
    /// 返り値: (受け, 受けが攻め筋を止める四ノビならその止め点, その後の攻め側の VCF)。
    fn implicit(&mut self, b: &mut Board, exclude: &[usize], last: usize, budget: Duration) -> Option<(Coord, Option<Coord>, VcfLine)> {
        let ds = self.attacker.other();
        // 攻め筋の点: ここに打つ四ノビ(トビ三の中止めなど)は、止めの1手ぶん攻めを長くする本物の受け
        let zone = self.threat_zone(b);
        let pos = self.position(b, ds);
        let five_before = five_points_all(b, self.d).len();
        let (lx, ly) = ((last % 15) as i32, (last / 15) as i32);
        let mut moves: Vec<usize> = (0..225)
            .filter(|&i| b.is_empty(i) && !exclude.contains(&i))
            .filter(|&i| {
                Coord::from_index(i).is_ok_and(|c| pos.inspect(c) == Ok(MoveEffect::Continue))
            })
            .collect();
        let dist = |i: usize| {
            let (x, y) = ((i % 15) as i32, (i / 15) as i32);
            (x - lx).abs().max((y - ly).abs())
        };
        moves.sort_by_key(|&i| dist(i));
        let start = Instant::now();
        let budget = budget.max(Duration::from_millis(300));
        // 6割で全候補の最短 VCF を測り、残りで同じ長さの候補の「攻め側の勝ち筋の数」を数える
        let until = start + budget.mul_f64(0.6);
        let tie_until = start + budget;
        // (受け, 攻め側の手数, VCF, 四ノビの止め点)
        let mut found: Vec<(usize, usize, VcfLine, Option<usize>)> = Vec::new();
        for i in moves {
            if Instant::now() >= until || self.cancel.load(Ordering::Relaxed) {
                break;
            }
            b.play(i, self.d);
            let four = five_points_all(b, self.d).len() > five_before;
            if !four {
                self.vcf.set_limits(until.max(Instant::now() + Duration::from_millis(100)), self.cancel.clone());
                if let VcfResult::Found(l) = self.vcf.shortest(b, self.a, 200_000, 60) {
                    found.push((i, l.attacker_moves(), l, None));
                }
            } else if zone.contains(&i) {
                // 攻め筋を止める四ノビ: 攻め側は止めるしかない(止め点が1つで打てるときだけ)。止めの1手 + その後の VCF
                let fives = five_points_all(b, self.d);
                let new: Vec<usize> = fives.into_iter().filter(|&p| b.is_empty(p)).collect();
                if new.len() == 1 {
                    let p = new[0];
                    let after = self.position(b, self.attacker);
                    if Coord::from_index(p).is_ok_and(|c| after.inspect(c) == Ok(MoveEffect::Continue)) {
                        b.play(p, self.a);
                        self.vcf.set_limits(until.max(Instant::now() + Duration::from_millis(100)), self.cancel.clone());
                        if let VcfResult::Found(l) = self.vcf.shortest(b, self.a, 200_000, 60) {
                            found.push((i, l.attacker_moves() + 1, l, Some(p)));
                        }
                        b.undo();
                    }
                }
            }
            b.undo();
        }
        // ① 攻め側の最短 VCF が最も長い受け。同じ長さなら、② 攻め側の勝ち筋(勝てる四の打ち方)が最も少ない受け
        // (外から止めたトビ三や、片方しか止めない両ミセのように、勝ち筋を多く残す受けを避ける)。
        // 並びは近い順なので、それ以外の同点は近い手
        let top = found.iter().map(|x| x.1).max();
        let mut best: Option<(usize, usize, VcfLine, Option<usize>)> = None;
        if let Some(top) = top {
            let tied: Vec<usize> = (0..found.len()).filter(|&k| found[k].1 == top).take(12).collect();
            let mut best_key: Option<(usize, usize)> = None;
            for (rank, &k) in tied.iter().enumerate() {
                // 同じ長さなら四ノビでない受けを先に(四ノビは勝ち筋を数えない)
                let wins = if found[k].3.is_some() {
                    usize::MAX
                } else if tied.len() > 1 && Instant::now() < tie_until && !self.cancel.load(Ordering::Relaxed) {
                    b.play(found[k].0, self.d);
                    let n = self.winning_fours(b, tie_until);
                    b.undo();
                    n
                } else {
                    usize::MAX
                };
                if best_key.is_none_or(|bk| (wins, rank) < bk) {
                    best_key = Some((wins, rank));
                    best = Some(found[k].clone());
                }
            }
        }
        best.map(|(i, _, l, blk)| (Coord::from_index(i).unwrap(), blk.and_then(|p| Coord::from_index(p).ok()), l))
            .or_else(|| crate::defence::best_resistance(b, self.attacker, Duration::from_millis(1500)).map(|(c, l)| (c, None, l)))
            .or_else(|| crate::defence::implicit_reply(b, self.attacker).map(|(c, l)| (c, None, l)))
    }
}

/// `before_vcf` と同じ数え方(攻め側が VCF に入るまでの手数)だが、部分木の中の受け側の四ノビは
/// その止めの1手を数えない。無駄な四を重ねるほど長く見えて②の判定をすり抜けるのを防ぐ。
/// `b` は `proof` の局面(攻め側の手番)。
fn before_vcf_no_fours(b: &mut Board, a: Color, proof: &OrProof, memo: &mut FastMap<usize, (bool, usize)>) -> (bool, usize) {
    let OrProof::Move { mv, kind, replies } = proof else {
        return (true, 0);
    };
    let d = a.opp();
    b.play(*mv, a);
    let (children_pure, longest) = match replies {
        AndProof::Win(_) => (true, 0),
        AndProof::Replies(children) => {
            let key = Arc::as_ptr(children) as *const () as usize;
            if let Some(&value) = memo.get(&key) {
                value
            } else {
                let five_before = five_points_all(b, d).len();
                let mut value = (true, 0);
                for (dd, child) in children.iter() {
                    b.play(*dd, d);
                    let four = five_points_all(b, d).len() > five_before;
                    let (child_pure, length) = before_vcf_no_fours(b, a, child, memo);
                    b.undo();
                    let length = if four { length.saturating_sub(1) } else { length };
                    value = (value.0 && child_pure, value.1.max(length));
                }
                memo.insert(key, value);
                value
            }
        }
    };
    b.undo();
    let pure = *kind == ThreatKind::Four && children_pure;
    (pure, if pure { 0 } else { 1 + longest })
}

/// 受け `c.info.mv` の後の部分証明 `p` で候補の手数を測る。`b` は受けの前の局面。
fn set_metrics(c: &mut Cand, b: &mut Board, a: Color, p: OrProof) {
    b.play(c.info.mv.index(), a.opp());
    c.info.before_vcf = before_vcf_no_fours(b, a, &p, &mut FastMap::default()).1;
    b.undo();
    c.info.depth = p.depth();
    c.info.answer = match &p {
        OrProof::Move { mv, .. } => Coord::from_index(*mv).ok(),
        OrProof::Vcf(l) => l.moves.first().and_then(|&m| Coord::from_index(m).ok()),
    };
    c.sub = p;
}

/// ② 邪魔しない四ノビの印を付ける: 止めの後も脅しが続き、止めの1手を除いた手数が
/// 四を使わない最長の受け(無ければ 0 = 攻め側がすぐ VCF に入る)を超えない四。
fn mark_idle_fours(cands: &mut [Cand]) {
    let best_plain = cands
        .iter()
        .filter(|c| !c.info.four)
        .map(|c| c.info.before_vcf)
        .max()
        .unwrap_or(0);
    for c in cands.iter_mut() {
        c.info.idle_four =
            c.info.four && c.info.keeps_threat && c.info.before_vcf.saturating_sub(1) <= best_plain;
    }
}

/// 選ぶ順: ① 長い順 → 四ノビでない手 → ③ 余詰の少ない順 → 未決着の少ない順 → 全手数の長い順 → 元の並び。
/// 手数が同じなら四ノビでない受けを先にする(余詰を減らせるのが四ノビだけなら、四ノビでない受けを選ぶ)。
/// 四ノビは手数が伸びるときだけ選ばれる。
fn rank_key(c: &DefCandidate) -> (std::cmp::Reverse<usize>, bool, usize, usize, std::cmp::Reverse<usize>) {
    (
        std::cmp::Reverse(c.before_vcf),
        c.four,
        c.alternatives.unwrap_or(1000),
        c.alt_unresolved,
        std::cmp::Reverse(c.depth),
    )
}

/// どの受けも攻め側の四追い(VCF)で負ける局面(`b` は受け側の手番、`last` は攻め側の直前の手)で、
/// いちばん強い受けを選ぶ: 攻め側の最短 VCF が最も長く、同じなら攻め側の勝ち筋が最も少ない受け
/// (トビ三の中止めのように、勝ち方の選択肢を狭める受け)。受け役が解答手順の受けを選び直すのに使う。
pub fn strongest_lost_reply(b: &mut Board, attacker: Stone, last: usize, budget: Duration, cancel: Arc<AtomicBool>) -> Option<(Coord, VcfLine)> {
    let a: Color = attacker.into();
    let mut ctx = Ctx {
        attacker,
        a,
        d: a.opp(),
        opt: SolveOptions::default(),
        deadline: Instant::now() + budget,
        cancel,
        vcf: Vcf::with_table(16),
    };
    ctx.implicit(b, &[], last, budget).map(|(c, _, l)| (c, l))
}

/// 証明木 `proof`(局面 `pos`、攻め側の手番)から、受け側を最適化した解答手順を作る。
/// `original` は元の解答手順(比較用)。
pub fn optimize_defence(
    pos: &Position,
    attacker: Stone,
    proof: &OrProof,
    original: &[(Coord, Stone, Option<ThreatKind>)],
    opt: &SolveOptions,
    dopt: &DefOptOptions,
    cancel: Arc<AtomicBool>,
) -> DefOptResult {
    let t0 = Instant::now();
    let a: Color = attacker.into();
    let ds = attacker.other();
    let mut ctx = Ctx {
        attacker,
        a,
        d: a.opp(),
        opt: SolveOptions {
            prune: dopt.prune,
            heuristic: None,
            verify: true,
            root_moves: None,
            observer: None,
            ..opt.clone()
        },
        deadline: t0 + dopt.time_limit,
        cancel: cancel.clone(),
        vcf: Vcf::with_table(16),
    };
    let c = |p: usize| Coord::from_index(p).unwrap();
    let mut b = Board::from_core(pos.board());
    let mut out: Line = Vec::new();
    let mut steps = Vec::new();
    let mut timed_out = false;
    let mut cur = proof.clone();
    loop {
        let (mv, kind, replies) = match cur {
            OrProof::Vcf(l) => {
                crate::append_vcf(&mut out, &l, attacker);
                break;
            }
            OrProof::Move { mv, kind, replies } => (mv, kind, replies),
        };
        // 残りの受けの手番の見積もり(VCF に入るまでの攻め側の手数)で持ち時間を分ける
        let remaining_nodes = before_vcf(
            &OrProof::Move {
                mv,
                kind,
                replies: replies.clone(),
            },
            &mut FastMap::default(),
        )
        .1
        .max(1);
        out.push((c(mv), attacker, Some(kind)));
        b.play(mv, a);
        let v = match replies {
            AndProof::Win(f) => {
                crate::push_finish(&mut out, &f, attacker);
                break;
            }
            AndProof::Replies(v) => v,
        };
        let index = out.len();
        let same_prefix = original.len() > index
            && original[..index]
                .iter()
                .zip(&out)
                .all(|(x, y)| x.0 == y.0);
        let original_here = same_prefix.then(|| original[index].0);
        let node_budget = if dopt.first_only { ctx.left() } else { ctx.left() / remaining_nodes as u32 };
        if ctx.stopped() {
            timed_out = true;
        }

        let zone = ctx.threat_zone(&mut b);
        let mut cands: Vec<Cand> = v
            .iter()
            .map(|(dd, sub)| {
                let (four, keeps_threat) = ctx.four_info(&mut b, *dd, sub, &zone);
                let mut cand = Cand {
                    info: DefCandidate {
                        mv: c(*dd),
                        before_vcf: 0,
                        depth: 0,
                        four,
                        idle_four: false,
                        keeps_threat,
                        refined: false,
                        alternatives: None,
                        alt_unresolved: 0,
                        answer: None,
                    },
                    sub: OrProof::Vcf(VcfLine {
                        moves: vec![],
                        finish: crate::vcf::Finish::Five(0),
                    }),
                };
                set_metrics(&mut cand, &mut b, a, sub.clone());
                cand
            })
            .collect();
        mark_idle_fours(&mut cands);
        let mut eligible: Vec<usize> = (0..cands.len()).filter(|&i| !cands[i].info.idle_four).collect();

        // 証明木の受けがどれもすぐ四追いで負ける(VCF までの手数 0)なら、証明木に無い受けも同じく負けなので、
        // 全部の受けを並べて比べる(中止めのように攻め側の勝ち筋を狭める受けが、証明木に載っていないことがある)
        let all_vcf = !eligible.is_empty() && eligible.iter().all(|&i| cands[i].info.before_vcf == 0);
        if eligible.is_empty() || all_vcf {
            // 証明木に無い受け(または邪魔しない四ノビだけ): 攻め側の VCF が最も長くなる受け
            let exclude: Vec<usize> = if all_vcf { Vec::new() } else { cands.iter().map(|x| x.info.mv.index()).collect() };
            let found = ctx.implicit(&mut b, &exclude, mv, node_budget.min(Duration::from_secs(3)));
            if all_vcf && found.is_none() {
                // 比べられなかった: 証明木の受けから選ぶ(下へ)
            } else if let Some((reply, block, line)) = found {
                out.push((reply, ds, None));
                if let Some(p) = block {
                    // 受けの四ノビ(攻め筋を止める四)を止める攻め側の手。止めの1手として数える
                    b.play(reply.index(), ctx.d);
                    let kind = crate::classify(&ctx.position(&b, attacker), attacker, p).unwrap_or(ThreatKind::Fukumi);
                    b.undo();
                    out.push((p, attacker, Some(if kind == ThreatKind::Four { ThreatKind::Fukumi } else { kind })));
                }
                steps.push(DefStep {
                    index,
                    chosen: reply,
                    original: original_here,
                    implicit: true,
                    candidates: cands.into_iter().map(|x| x.info).collect(),
                });
                crate::append_vcf(&mut out, &line, attacker);
                break;
            } else {
                break;
            }
        }

        if !timed_out && eligible.len() > 1 {
            let node_end = Instant::now() + node_budget;
            // ① 部分木の最短化: 一番長く見える受けから順に測り直し、先頭が測り直し済みになるまで
            let refine_end = Instant::now() + node_budget.mul_f64(0.6);
            let slice = (node_budget.mul_f64(0.6) / eligible.len().min(4) as u32)
                .max(Duration::from_millis(300));
            loop {
                if ctx.stopped() || Instant::now() + Duration::from_millis(150) >= refine_end {
                    break;
                }
                let top_bv = eligible.iter().map(|&i| cands[i].info.before_vcf).max().unwrap_or(0);
                // 先頭(最長)のうち未測定のもの。最長が全部測定済みなら終わり
                let next = eligible
                    .iter()
                    .copied()
                    .filter(|&i| cands[i].info.before_vcf == top_bv && !cands[i].info.refined)
                    .max_by_key(|&i| cands[i].info.depth);
                let Some(i) = next else { break };
                let s = slice.min(refine_end.saturating_duration_since(Instant::now()));
                ctx.refine(&mut b, &mut cands[i], s);
            }
            // ③ ①が同じ受けの中で、次の攻め手の余詰を数える
            let top_bv = eligible.iter().map(|&i| cands[i].info.before_vcf).max().unwrap_or(0);
            let mut tied: Vec<usize> = eligible
                .iter()
                .copied()
                .filter(|&i| cands[i].info.before_vcf == top_bv)
                .collect();
            tied.sort_by_key(|&i| std::cmp::Reverse(cands[i].info.depth));
            tied.truncate(4);
            if tied.len() > 1 && !ctx.stopped() {
                let left = node_end.saturating_duration_since(Instant::now());
                let slice = left / tied.len() as u32;
                if slice >= Duration::from_millis(200) {
                    for &i in &tied {
                        if ctx.stopped() {
                            break;
                        }
                        ctx.count_alternatives(&mut b, &mut cands[i], slice);
                    }
                }
            }
        }

        // 測り直しで手数が変わるので②を判定し直す(候補が無くなるなら前の判定のまま)
        mark_idle_fours(&mut cands);
        let again: Vec<usize> = (0..cands.len()).filter(|&i| !cands[i].info.idle_four).collect();
        if !again.is_empty() {
            eligible = again;
        }
        let best = *eligible
            .iter()
            .min_by_key(|&&i| (rank_key(&cands[i].info), i))
            .unwrap();
        let chosen = cands[best].info.mv;
        let next = cands[best].sub.clone();
        out.push((chosen, ds, None));
        b.play(chosen.index(), ctx.d);
        steps.push(DefStep {
            index,
            chosen,
            original: original_here,
            implicit: false,
            candidates: cands.into_iter().map(|x| x.info).collect(),
        });
        cur = next;
        if dopt.first_only {
            break;
        }
    }
    // 黒が禁手で四を止める手(四四の止め点の選び方)を直す
    crate::defence::fix_forbidden_blocks(&Board::from_core(pos.board()), attacker, &mut out);
    let before_vcf_original = line_before_vcf(original, attacker);
    let before_vcf_optimized = line_before_vcf(&out, attacker);
    let changed = original.len() != out.len() || original.iter().zip(&out).any(|(x, y)| x.0 != y.0);
    DefOptResult {
        before_vcf_original,
        before_vcf_optimized,
        depth_original: attacker_count(original, attacker),
        depth_optimized: attacker_count(&out, attacker),
        changed,
        line: out,
        steps,
        elapsed: t0.elapsed(),
        timed_out: timed_out || Instant::now() >= ctx.deadline,
        cancelled: cancel.load(Ordering::Relaxed),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_moves_before_vcf_on_a_line() {
        let p = |l: &str| Coord::parse_label(l).unwrap();
        let line = vec![
            (p("H8"), Stone::Black, Some(ThreatKind::OpenThree)),
            (p("H9"), Stone::White, None),
            (p("I8"), Stone::Black, Some(ThreatKind::Mise)),
            (p("I9"), Stone::White, None),
            (p("J8"), Stone::Black, Some(ThreatKind::Four)),
            (p("K8"), Stone::White, None),
            (p("L8"), Stone::Black, None),
        ];
        assert_eq!(line_before_vcf(&line, Stone::Black), 2);
        assert_eq!(attacker_count(&line, Stone::Black), 4);
    }

    /// 問題2(h8h9i8g8i10j9)の証明から受けを最適化しても、手順は五で終わる正しい手順になる。
    #[test]
    fn optimized_line_reaches_five() {
        use renju_core::Game;
        let mut board = Board::new();
        for (i, l) in ["H8", "H9", "I8", "G8", "I10", "J9"].iter().enumerate() {
            let col = if i % 2 == 0 { Color::Black } else { Color::White };
            board.play(Coord::parse_label(l).unwrap().index(), col);
        }
        let pos = Position::new(board.to_core(), Stone::Black, RuleSpec::Renju, PlayContext::FreePlay);
        let opt = SolveOptions {
            time_limit: Duration::from_secs(20),
            tt_entries_log2: 20,
            ..Default::default()
        };
        let r = crate::solve_vct(&pos, Stone::Black, &opt, Arc::new(AtomicBool::new(false)));
        assert_eq!(r.status, VctStatus::Proven);
        let o = optimize_defence(
            &pos,
            Stone::Black,
            r.proof.as_ref().unwrap(),
            &r.main_line,
            &opt,
            &DefOptOptions {
                time_limit: Duration::from_secs(4),
                prune: false,
                first_only: false,
            },
            Arc::new(AtomicBool::new(false)),
        );
        let mut g = Game::from_position(pos).unwrap();
        let n = o.line.len();
        for (i, (c, s, _)) in o.line.iter().enumerate() {
            assert_eq!(g.position().side_to_move(), *s);
            let e = g.play(*c).unwrap();
            if i + 1 == n {
                assert_eq!(e, MoveEffect::Win { winner: Stone::Black });
            } else {
                assert_eq!(e, MoveEffect::Continue);
            }
        }
        assert!(o.before_vcf_optimized >= 1);
    }
}

// ---- 手で直した解答手順の妥当性チェック ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckLevel {
    Ok,
    Warn,
    Error,
}

/// 1手ごとの判定。`code` は UI の翻訳キーに使う短い名前。
#[derive(Clone, Debug)]
pub struct LineCheck {
    /// 手順の何手目か(0 から)。手順全体についての判定は None
    pub index: Option<usize>,
    pub level: CheckLevel,
    pub code: &'static str,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct Validation {
    /// エラーなし(警告はあってもよい)
    pub ok: bool,
    pub reaches_five: bool,
    pub checks: Vec<LineCheck>,
    /// 各手の種類(攻め側の脅しだけ。受け・止め・五は None)
    pub kinds: Vec<Option<ThreatKind>>,
    pub before_vcf: usize,
    pub attacker_moves: usize,
    pub elapsed: Duration,
    pub cancelled: bool,
}

fn check(checks: &mut Vec<LineCheck>, index: Option<usize>, level: CheckLevel, code: &'static str, detail: String) {
    checks.push(LineCheck {
        index,
        level,
        code,
        detail,
    });
}

/// 局面 `pos`(攻め側の手番)から手順 `line` を並べて調べる:
/// 合法か・五で終わるか・攻め側の各手が脅しで詰みにつながるか(この手に固定した VCT の証明、`time_limit` を分けて使う)・
/// 受けが四を止めているか・受け側の邪魔しない四ノビ(規則②)を使っていないか。
pub fn validate_line(
    pos: &Position,
    attacker: Stone,
    line: &[Coord],
    time_limit: Duration,
    prune: bool,
    cancel: Arc<AtomicBool>,
) -> Validation {
    use renju_core::Game;
    let t0 = Instant::now();
    let deadline = t0 + time_limit;
    let a: Color = attacker.into();
    let d = a.opp();
    let mut checks = Vec::new();
    let mut kinds = vec![None; line.len()];
    let fin = |mut checks: Vec<LineCheck>, kinds: Vec<Option<ThreatKind>>, reaches_five: bool| {
        checks.sort_by_key(|c| c.index.map_or(usize::MAX, |i| i));
        let ok = !checks.iter().any(|c| c.level == CheckLevel::Error);
        let tagged: Line = line
            .iter()
            .enumerate()
            .map(|(i, &c)| {
                let s = if i % 2 == 0 { attacker } else { attacker.other() };
                (c, s, kinds[i])
            })
            .collect();
        Validation {
            ok,
            reaches_five,
            before_vcf: line_before_vcf(&tagged, attacker),
            attacker_moves: attacker_count(&tagged, attacker),
            checks,
            kinds,
            elapsed: t0.elapsed(),
            cancelled: cancel.load(Ordering::Relaxed),
        }
    };
    if pos.side_to_move() != attacker {
        check(&mut checks, None, CheckLevel::Error, "notAttackerTurn", String::new());
        return fin(checks, kinds, false);
    }
    if line.is_empty() {
        check(&mut checks, None, CheckLevel::Error, "empty", String::new());
        return fin(checks, kinds, false);
    }
    let Ok(mut g) = Game::from_position(Position::new(
        pos.board().clone(),
        attacker,
        RuleSpec::Renju,
        PlayContext::FreePlay,
    )) else {
        check(&mut checks, None, CheckLevel::Error, "badPosition", String::new());
        return fin(checks, kinds, false);
    };
    let mut b = Board::from_core(pos.board());
    let mut vcf = Vcf::with_table(16);
    // 詰みの確認をする攻め手: (手順の位置, その手の前の局面, 手)
    let mut to_prove: Vec<(usize, Position, Coord)> = Vec::new();
    let mut reaches_five = false;
    for (i, &mv) in line.iter().enumerate() {
        if reaches_five {
            check(&mut checks, Some(i), CheckLevel::Error, "afterFive", String::new());
            break;
        }
        let here = g.position().clone();
        let stone = here.side_to_move();
        let effect = match here.inspect(mv) {
            Ok(e) => e,
            Err(e) => {
                check(&mut checks, Some(i), CheckLevel::Error, "illegal", e.to_string());
                return fin(checks, kinds, false);
            }
        };
        if stone == attacker {
            let threats = five_points_all(&b, d);
            if effect == (MoveEffect::Win { winner: attacker }) {
                reaches_five = true;
                check(&mut checks, Some(i), CheckLevel::Ok, "five", String::new());
            } else if !threats.is_empty() {
                if threats.contains(&mv.index()) {
                    check(&mut checks, Some(i), CheckLevel::Ok, "forcedBlock", String::new());
                } else {
                    check(&mut checks, Some(i), CheckLevel::Error, "mustBlock", String::new());
                }
            } else {
                match crate::classify(&here, attacker, mv) {
                    Some(k) => {
                        kinds[i] = Some(k);
                        to_prove.push((i, here.clone(), mv));
                    }
                    None => check(&mut checks, Some(i), CheckLevel::Error, "notThreat", String::new()),
                }
            }
        } else {
            if matches!(effect, MoveEffect::Win { .. }) {
                check(&mut checks, Some(i), CheckLevel::Error, "defenderFive", String::new());
                return fin(checks, kinds, false);
            }
            let stops = five_points_all(&b, a);
            if !stops.is_empty() && !stops.contains(&mv.index()) {
                check(&mut checks, Some(i), CheckLevel::Warn, "missedBlock", String::new());
            }
            let forced = !stops.is_empty();
            // 三・ミセ・フクミを止めていない(もっと粘る受けがある): 手順として致命的
            if !forced && !cancel.load(Ordering::Relaxed) {
                if let Some(better) = crate::defence::threat_not_stopped(&mut b, attacker, mv, Duration::from_millis(1000)) {
                    check(&mut checks, Some(i), CheckLevel::Error, "notStopped", better.label());
                }
            }
            // 規則②: 攻め筋を邪魔しない四ノビ(四を止める手は受け側に選択の余地がないので調べない)
            let before = if forced { usize::MAX } else { five_points_all(&b, d).len() };
            b.play(mv.index(), d);
            let after = five_points_all(&b, d);
            if after.len() > before {
                let block = line
                    .get(i + 1)
                    .map(|c| c.index())
                    .filter(|p| after.contains(p))
                    .or(after.first().copied());
                if let Some(p) = block.filter(|&p| b.is_empty(p)) {
                    b.play(p, a);
                    vcf.set_limits(
                        Instant::now() + Duration::from_millis(400),
                        Arc::new(AtomicBool::new(false)),
                    );
                    if vcf.search(&mut b, a, 200_000).is_found() {
                        check(&mut checks, Some(i), CheckLevel::Warn, "idleFour", String::new());
                    }
                    b.undo();
                }
            }
            b.undo();
        }
        if g.play(mv).is_err() {
            check(&mut checks, Some(i), CheckLevel::Error, "illegal", String::new());
            return fin(checks, kinds, false);
        }
        b.play(mv.index(), if stone == attacker { a } else { d });
    }
    // 白の四で、黒の止め点がどれも禁手: 黒は止められないので白の勝ち
    if !reaches_five && crate::defence::unstoppable_four(g.position(), attacker) {
        reaches_five = true;
        check(&mut checks, Some(line.len() - 1), CheckLevel::Ok, "forbiddenBlock", String::new());
    }
    if !reaches_five {
        check(&mut checks, None, CheckLevel::Error, "noFive", String::new());
    }
    // 攻め側の各手から詰みがあるか(この手を初手に固定した VCT の証明)
    let n = to_prove.len();
    for (k, (i, here, mv)) in to_prove.into_iter().enumerate() {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() || cancel.load(Ordering::Relaxed) {
            check(&mut checks, Some(i), CheckLevel::Warn, "unverified", String::new());
            continue;
        }
        let o = SolveOptions {
            time_limit: (left / (n - k) as u32).max(Duration::from_millis(200)),
            root_moves: Some(vec![mv.index()]),
            tt_entries_log2: 20,
            prune,
            ..Default::default()
        };
        let r = crate::solve_vct(&here, attacker, &o, cancel.clone());
        match r.status {
            VctStatus::Proven => check(&mut checks, Some(i), CheckLevel::Ok, "winning", String::new()),
            VctStatus::NotFound if r.stats.unsure == 0 && !prune => {
                check(&mut checks, Some(i), CheckLevel::Error, "notWinning", String::new())
            }
            _ => check(&mut checks, Some(i), CheckLevel::Warn, "unverified", String::new()),
        }
    }
    fin(checks, kinds, reaches_five)
}

#[cfg(test)]
mod validate_tests {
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
    fn accepts_the_solver_line_and_rejects_a_broken_one() {
        let pos = pos_of(&["H8", "H9", "I8", "G8", "I10", "J9"]);
        let opt = SolveOptions {
            time_limit: Duration::from_secs(20),
            tt_entries_log2: 20,
            ..Default::default()
        };
        let no = || Arc::new(AtomicBool::new(false));
        let r = crate::solve_vct(&pos, Stone::Black, &opt, no());
        let line: Vec<Coord> = r.main_line.iter().map(|m| m.0).collect();
        let v = validate_line(&pos, Stone::Black, &line, Duration::from_secs(10), false, no());
        assert!(v.ok, "{:?}", v.checks);
        assert!(v.reaches_five);
        // 最後の五を抜くと五に届かない
        let v = validate_line(&pos, Stone::Black, &line[..line.len() - 1], Duration::from_secs(5), false, no());
        assert!(!v.ok);
        assert!(v.checks.iter().any(|c| c.code == "noFive"));
        // 打てない点(石の上)
        let bad = vec![Coord::parse_label("H8").unwrap()];
        let v = validate_line(&pos, Stone::Black, &bad, Duration::from_secs(1), false, no());
        assert!(v.checks.iter().any(|c| c.code == "illegal"));
    }
}
