//! 最短化モード。VCT を証明したあと、攻め側の不要な手を省いて手数をなるべく短くする。
//!
//! 手数は詰め連珠の手数(`OrProof::puzzle_depth`): 防御側が一番長く粘ったときの攻め側の手数で、最後の四追い(VCF)はまとめて1手。同じなら四追いも含めた全体(`OrProof::depth`)の短いほう。
//! 手順:
//!  1. 証明木の各節点を、より短い VCF で置き換えられるか調べる(VCF の最短化)。
//!  2. 攻め手の上限を (現在の手数 − 1) 以下にして df-pn+ を最初から読み直す。
//!     上限は「VCF 以外の脅しの数」(重みをすべて 1 にする `unit_weights`)なので、
//!     上限内に証明がなければ、それより短い VCT はない(下限)。
//!  3. 見つかった証明は 1 を当ててから検証器を通し、通ったものだけ採用する。
//!  4. 上限を下げて繰り返す。上限内の反証(読み切り)で終われば「最短確定」。
//!
//! 複数コアでは (手数−1), (手数−2), … を別スレッドで同時に読む。

use crate::board::{Board, Color};
use crate::dfpn::SolveOptions;
use crate::fasthash::{FastMap, FastSet};
use crate::proof::{AndProof, OrProof};
use crate::vcf::{Vcf, VcfLine, VcfResult};
use crate::verify::Verifier;
use crate::{solve_vct, VctResult, VctStatus};
use renju_core::{PlayContext, Position, RuleSpec, Stone};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// 最短化の指定。
#[derive(Clone, Debug)]
pub struct MinimizeOptions {
    /// 最初の証明で使い残した時間に足す、最短化の追加時間。
    pub extra_time: Duration,
    /// 同時に読む上限の数。None ならコア数(最大 3)。
    pub threads: Option<usize>,
}

impl Default for MinimizeOptions {
    fn default() -> Self {
        MinimizeOptions {
            extra_time: Duration::from_secs(30),
            threads: None,
        }
    }
}

/// 最短化の結果。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MinimizeInfo {
    /// 最短化前の攻め側の手数(最長の粘りに対して)。
    pub before: u32,
    /// 最短化後の手数。
    pub after: u32,
    /// true: この探索の範囲で、より短い VCT はないと読み切った(最短確定)。
    /// false: 時間切れなどで、まだ短くできるかもしれない(短縮途中)。
    pub exact: bool,
    /// 最短化にかかった時間。
    pub elapsed: Duration,
    /// 読み直しの回数。
    pub rounds: u32,
}

/// 証明木の各節点を、より短い VCF で置き換える。盤 b は呼び出し前の局面(攻め側の手番)。
struct Shortener {
    vcf: Vcf,
    att: Color,
    deadline: Instant,
    cache: FastMap<(u64, usize), Option<VcfLine>>,
    changed: bool,
}

impl Shortener {
    fn shorter_vcf(&mut self, b: &mut Board, max: usize, budget: u64) -> Option<VcfLine> {
        let key = (b.key(self.att), max);
        if let Some(c) = self.cache.get(&key) {
            return c.clone();
        }
        let r = match self.vcf.shortest(b, self.att, budget, max) {
            VcfResult::Found(l) if l.attacker_moves() <= max => Some(l),
            _ => None,
        };
        self.cache.insert(key, r.clone());
        r
    }

    fn or(&mut self, b: &mut Board, p: &OrProof) -> OrProof {
        let d = p.depth();
        if d >= 2 && Instant::now() < self.deadline {
            let budget = if matches!(p, OrProof::Vcf(_)) {
                100_000
            } else {
                10_000
            };
            if let Some(l) = self.shorter_vcf(b, d - 1, budget) {
                self.changed = true;
                return OrProof::Vcf(l);
            }
        }
        match p {
            OrProof::Vcf(_) => p.clone(),
            OrProof::Move { mv, kind, replies } => {
                let att = self.att;
                b.play(*mv, att);
                let replies = match replies {
                    AndProof::Win(f) => AndProof::Win(f.clone()),
                    AndProof::Replies(v) => {
                        let mut out = Vec::with_capacity(v.len());
                        for (d, sub) in v.iter() {
                            b.play(*d, att.opp());
                            out.push((*d, self.or(b, sub)));
                            b.undo();
                        }
                        AndProof::Replies(out.into())
                    }
                };
                b.undo();
                OrProof::Move {
                    mv: *mv,
                    kind: *kind,
                    replies,
                }
            }
        }
    }
}

/// 証明木の VCF 末端・節点を最短化し、検証を通ったものだけ返す。短くならなければ元のまま。
fn refine(
    pos: &Position,
    attacker: Stone,
    proof: &OrProof,
    vcf_budget: u32,
    deadline: Instant,
) -> OrProof {
    let mut b = Board::from_core(pos.board());
    let mut s = Shortener {
        vcf: Vcf::new(),
        att: attacker.into(),
        deadline,
        cache: Default::default(),
        changed: false,
    };
    let p2 = s.or(&mut b, proof);
    if s.changed && p2.depth() < proof.depth() {
        let mut v = Verifier::new(attacker, vcf_budget as u64 * 10);
        if v.verify(pos.board(), &p2).is_ok() {
            return p2;
        }
    }
    proof.clone()
}

/// 証明木の「最長の枝」を局所的に短く組み直す(手数を target 以下にする)。
/// 全体を読み直しても末端の VCF が長くて短くならないとき、深い部分だけを短くできる。
struct Improver<'a> {
    attacker: Stone,
    att: Color,
    opt: &'a SolveOptions,
    deadline: Instant,
    cancel: Arc<AtomicBool>,
    vcf: Vcf,
    vcache: FastMap<(u64, usize), Option<VcfLine>>,
    /// この回で上限 target を満たせなかった局面(同じ失敗を繰り返さない)
    fails: FastSet<(u64, u32)>,
}

impl Improver<'_> {
    fn expired(&self) -> bool {
        Instant::now() >= self.deadline || self.cancel.load(Ordering::Relaxed)
    }

    fn vcf_shorter(&mut self, b: &mut Board, max: usize, budget: u64) -> Option<VcfLine> {
        let key = (b.key(self.att), max);
        if let Some(c) = self.vcache.get(&key) {
            return c.clone();
        }
        let r = match self.vcf.shortest(b, self.att, budget, max) {
            VcfResult::Found(l) if l.attacker_moves() <= max => Some(l),
            _ => None,
        };
        self.vcache.insert(key, r.clone());
        r
    }

    /// 局面 b(攻め側の手番)の部分証明 p を、手数 target 以下にする。できなければ None。
    /// `direct` が true なら、構造を保てないとき df-pn+ でこの局面を読み直す。
    fn improve(
        &mut self,
        b: &mut Board,
        p: &OrProof,
        target: u32,
        direct: bool,
    ) -> Option<OrProof> {
        if p.depth() as u32 <= target {
            return Some(p.clone());
        }
        if target == 0 || self.expired() {
            return None;
        }
        let key = (b.key(self.att), target);
        if self.fails.contains(&key) {
            return None;
        }
        let r = self.try_improve(b, p, target, direct);
        if r.is_none() {
            self.fails.insert(key);
        }
        r
    }

    fn try_improve(
        &mut self,
        b: &mut Board,
        p: &OrProof,
        target: u32,
        direct: bool,
    ) -> Option<OrProof> {
        // 1) この局面に、より短い VCF がある
        if let Some(l) = self.vcf_shorter(b, target as usize, 20_000) {
            return Some(OrProof::Vcf(l));
        }
        // 2) 構造を保つ: 手数が target を超える受けだけを、target-1 以下に組み直す
        if let OrProof::Move {
            mv,
            kind,
            replies: AndProof::Replies(v),
        } = p
        {
            let att = self.att;
            b.play(*mv, att);
            let mut out = Vec::with_capacity(v.len());
            let mut ok = true;
            for (d, sub) in v.iter() {
                b.play(*d, att.opp());
                let r = self.improve(b, sub, target - 1, true);
                b.undo();
                match r {
                    Some(x) => out.push((*d, x)),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            b.undo();
            if ok {
                return Some(OrProof::Move {
                    mv: *mv,
                    kind: *kind,
                    replies: AndProof::Replies(out.into()),
                });
            }
        }
        // 3) この局面を、手数の上限 target で読み直す
        if direct {
            let left = self.deadline.saturating_duration_since(Instant::now());
            let slice = (left / 6).max(Duration::from_millis(300)).min(left);
            let pos = Position::new(
                b.to_core(),
                self.attacker,
                RuleSpec::Renju,
                PlayContext::FreePlay,
            );
            let o = SolveOptions {
                time_limit: slice,
                unit_weights: true,
                max_cap: Some(target),
                start_cap: None,
                verify: true,
                heuristic: None,
                root_moves: None,
                ..self.opt.clone()
            };
            let r = solve_vct(&pos, self.attacker, &o, self.cancel.clone());
            if let (VctStatus::Proven, Some(q)) = (r.status, r.proof) {
                let q = refine(&pos, self.attacker, &q, self.opt.vcf_budget, self.deadline);
                if q.depth() as u32 <= target {
                    return Some(q);
                }
            }
        }
        None
    }
}

/// 検証済みの結果 `res`(Proven)を最短化する。それ以外の結果はそのまま返す。
/// `opt` は元の探索の設定(時間制限は最初の証明で使い残した分だけが最短化に回る)。
pub fn minimize(
    pos: &Position,
    attacker: Stone,
    res: VctResult,
    opt: &SolveOptions,
    mopt: &MinimizeOptions,
    cancel: Arc<AtomicBool>,
) -> VctResult {
    let mut res = res;
    if res.status != VctStatus::Proven {
        return res;
    }
    let Some(first) = res.proof.take() else {
        return res;
    };
    let t0 = Instant::now();
    let left = opt.time_limit.saturating_sub(res.stats.elapsed);
    let deadline = t0 + left + mopt.extra_time;
    let cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let width = mopt.threads.unwrap_or(cores).clamp(1, 3);

    let before = first.puzzle_depth() as u32;
    let mut best = refine(pos, attacker, &first, opt.vcf_budget, deadline);
    // 詰め連珠の手数(四追いはまとめて1手)で比べ、同じなら四追いも含めた全体の短いほう
    let key = |p: &OrProof| (p.puzzle_depth(), p.depth());
    // この値以下の手数の証明はない(読み切り。詰め連珠の手数)
    let mut lower: u32 = 0;
    let mut rounds = 0u32;
    let mut exact = false;
    // 1手(最初から四追い)で詰むか
    if best.puzzle_depth() > 1 {
        let mut b = Board::from_core(pos.board());
        let mut vcf = Vcf::with_table(18);
        vcf.set_limits(deadline, cancel.clone());
        match vcf.search(&mut b, attacker.into(), (opt.vcf_budget as u64).max(2_000_000)) {
            VcfResult::Found(l) => {
                let p = OrProof::Vcf(l);
                let mut v = Verifier::new(attacker, opt.vcf_budget as u64 * 10);
                if v.verify(pos.board(), &p).is_ok() {
                    best = p;
                }
            }
            VcfResult::NotFound => lower = 1,
            VcfResult::Unknown => {}
        }
    }

    while !cancel.load(Ordering::Relaxed) && Instant::now() < deadline {
        let cur = best.puzzle_depth() as u32;
        if cur <= lower + 1 {
            exact = true;
            break;
        }
        // 読む上限(四追い以外の脅しの数): 上限 t の証明は詰め連珠の手数で t+1 以下なので、
        // (cur-1) 手以下を探すには上限 cur-2, cur-3, … (lower 以下を探しても意味がないものは除く)
        let targets: Vec<u32> = (2..=width as u32 + 1)
            .map(|j| cur.saturating_sub(j))
            .filter(|&t| t >= 1 && t + 1 > lower)
            .collect();
        if targets.is_empty() {
            exact = cur <= lower + 1;
            break;
        }
        rounds += 1;
        let flags: Vec<Arc<AtomicBool>> = targets
            .iter()
            .map(|_| Arc::new(AtomicBool::new(false)))
            .collect();
        // (上限, 結果: 証明なら検証済みの証明と手数)
        let found: Mutex<Vec<(u32, Option<OrProof>)>> = Mutex::new(Vec::new());
        let disproved: Mutex<u32> = Mutex::new(0);
        let running = std::sync::atomic::AtomicUsize::new(targets.len());
        std::thread::scope(|sc| {
            sc.spawn(|| {
                // 利用者の中止を全探索へ伝える
                while running.load(Ordering::Relaxed) > 0 {
                    if cancel.load(Ordering::Relaxed) {
                        flags.iter().for_each(|f| f.store(true, Ordering::Relaxed));
                    }
                    std::thread::sleep(Duration::from_millis(20));
                }
            });
            for (j, &t) in targets.iter().enumerate() {
                let (flags, found, disproved, targets, running) =
                    (&flags, &found, &disproved, &targets, &running);
                sc.spawn(move || {
                    let o = SolveOptions {
                        time_limit: deadline.saturating_duration_since(Instant::now()),
                        unit_weights: true,
                        max_cap: Some(t),
                        start_cap: None,
                        verify: true,
                        heuristic: None,
                        ..opt.clone()
                    };
                    let r = solve_vct(pos, attacker, &o, flags[j].clone());
                    if std::env::var_os("VCT_TRACE").is_some() {
                        eprintln!(
                            "minimize: target={t} status={:?} unsure={} depth={:?} puzzle={:?} elapsed={:?}",
                            r.status,
                            r.stats.unsure,
                            r.proof.as_ref().map(|p| p.depth()),
                            r.proof.as_ref().map(|p| p.puzzle_depth()),
                            r.stats.elapsed
                        );
                    }
                    match (r.status, r.proof) {
                        (VctStatus::Proven, Some(p)) => {
                            let p = refine(pos, attacker, &p, opt.vcf_budget, deadline);
                            let d = p.puzzle_depth() as u32;
                            if d < cur {
                                // この手数より短い証明を出せない上限の担当は不要
                                for (i, &ti) in targets.iter().enumerate() {
                                    if i != j && ti + 1 >= d {
                                        flags[i].store(true, Ordering::Relaxed);
                                    }
                                }
                            }
                            found.lock().unwrap().push((t, Some(p)));
                        }
                        (VctStatus::NotFound, _) if r.stats.unsure == 0 => {
                            // 上限 t までの証明はない: t 以下の上限を読む担当は不要
                            for (i, &ti) in targets.iter().enumerate() {
                                if i != j && ti <= t {
                                    flags[i].store(true, Ordering::Relaxed);
                                }
                            }
                            let mut d = disproved.lock().unwrap();
                            // 上限 t で詰みがない: 詰め連珠の手数で t+1 以下の詰みはない
                            *d = (*d).max(t + 1);
                        }
                        _ => {}
                    }
                    running.fetch_sub(1, Ordering::Relaxed);
                });
            }
        });
        lower = lower.max(disproved.into_inner().unwrap());
        let mut progressed = false;
        for (_, p) in found.into_inner().unwrap() {
            if let Some(p) = p {
                if key(&p) < key(&best) {
                    best = p;
                    progressed = true;
                }
            }
        }
        if !progressed {
            // 全体の読み直しでは進まなかった: 証明木の最長の枝を局所的に組み直す
            let cur = best.puzzle_depth() as u32;
            if cur > lower + 1 && !cancel.load(Ordering::Relaxed) && Instant::now() < deadline {
                let mut b = Board::from_core(pos.board());
                let mut im = Improver {
                    attacker,
                    att: attacker.into(),
                    opt,
                    deadline,
                    cancel: cancel.clone(),
                    vcf: Vcf::new(),
                    vcache: Default::default(),
                    fails: Default::default(),
                };
                // 局所の組み直しは全体の手数(四追いの四も数える)で短くし、詰め連珠の手数で比べて採用する
                if let Some(p2) = im.improve(&mut b, &best, (best.depth() as u32).saturating_sub(1), false) {
                    let mut v = Verifier::new(attacker, opt.vcf_budget as u64 * 10);
                    if key(&p2) < key(&best) && v.verify(pos.board(), &p2).is_ok() {
                        best = p2;
                        progressed = true;
                    }
                }
            }
        }
        if !progressed {
            // 進まなかった: 反証で下限が決まっていれば確定、そうでなければ時間切れなど
            exact = (best.puzzle_depth() as u32) <= lower + 1;
            break;
        }
    }

    let after = best.puzzle_depth() as u32;
    if after <= lower + 1 {
        exact = true;
    }
    res.main_line = crate::main_line_at(pos.board(), &best, attacker, None);
    res.proof = Some(best);
    res.minimize = Some(MinimizeInfo {
        before,
        after,
        exact,
        elapsed: t0.elapsed(),
        rounds,
    });
    res
}
