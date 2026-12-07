//! 余詰検索。VCT が検証済みの局面で、正解の初手以外の初手から詰みがあるかを制限時間まで探す。
//!
//! - 候補は根の脅し手すべて(正解の初手を除く)。有望な順に並べ、1手あたりの持ち時間を
//!   0.5秒 → 2秒 → 8秒 → … と増やしながら、制限時間まで何周も読む(複数コアで同時に読む)。
//! - 詰みが見つかった手は、証明を検証器に通したものだけを余詰とする。見つかり次第 `on_found` に渡す。
//! - VCF は余詰に数えない: 局面そのものに VCF があるときは検索しない(`vcf_position`)。
//!   初手を変えた詰みが四だけで続く(VCF そのもの)なら数えない。
//! - 「発見できず」(この生成規則で読み切った)手は候補から外す。
//!
//! `along_line` は正解手順に沿って、攻め側の手番ごとに余詰検索を進める(防御側は正解手順の手を打つ)。

use crate::board::Board;
use crate::dfpn::{self, SolveOptions};
use crate::proof::{AndProof, OrProof};
use crate::threat::ThreatKind;
use crate::{solve_vct, VctResult, VctStatus};
use renju_core::{Coord, Game, PlayContext, Position, RuleSpec, Stone};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// 余詰検索の指定。
#[derive(Clone, Debug)]
pub struct AltOptions {
    /// 制限時間(この時間いっぱい探し続ける)。
    pub time_limit: Duration,
    /// 1手あたりの最初の持ち時間。周ごとに4倍にする。
    pub first_slice: Duration,
    /// 同時に読む手の数。None ならコア数。
    pub threads: Option<usize>,
}

impl Default for AltOptions {
    fn default() -> Self {
        AltOptions {
            time_limit: Duration::from_secs(30),
            first_slice: Duration::from_millis(500),
            threads: None,
        }
    }
}

/// 見つかった余詰(初手を変えた詰み)。
#[derive(Clone, Debug)]
pub struct AltFound {
    pub mv: Coord,
    pub kind: Option<ThreatKind>,
    /// 検証済みの証明と主手順(初手 mv から)。
    pub result: VctResult,
}

/// 余詰検索の結果。
#[derive(Clone, Debug, Default)]
pub struct AltSummary {
    /// 局面に VCF がある(VCF は余詰に数えないので検索しなかった)。
    pub vcf_position: bool,
    /// 読んだ初手の候補の数(正解の初手を除く)。
    pub candidates: usize,
    pub found: Vec<AltFound>,
    /// 四だけで続く詰み(VCF)だったので数えなかった初手。
    pub vcf_only: Vec<Coord>,
    /// 「発見できず」(読み切り)の初手。
    pub refuted: Vec<Coord>,
    /// 制限時間内に決着しなかった初手。
    pub unresolved: Vec<Coord>,
    pub elapsed: Duration,
    /// 時間いっぱい前に全候補の決着がついた。
    pub complete: bool,
    pub cancelled: bool,
}

/// 証明が四だけで続く(VCF そのもの)か。
pub fn is_pure_vcf(p: &OrProof) -> bool {
    match p {
        OrProof::Vcf(_) => true,
        OrProof::Move { kind, replies, .. } => {
            *kind == ThreatKind::Four
                && match replies {
                    AndProof::Win(_) => true,
                    AndProof::Replies(v) => v.iter().all(|(_, o)| is_pure_vcf(o)),
                }
        }
    }
}

/// 根の脅し手(有望な順)。局面に VCF があれば None。
fn root_candidates(
    pos: &Position,
    attacker: Stone,
    opt: &SolveOptions,
    cancel: Arc<AtomicBool>,
) -> Option<Vec<(usize, Option<ThreatKind>)>> {
    let mut b = Board::from_core(pos.board());
    let o = SolveOptions {
        root_moves: None,
        heuristic: None,
        tt_entries_log2: 16,
        ..opt.clone()
    };
    let mut s = dfpn::Solver::new(attacker.into(), o, cancel);
    let kids = s.debug_or_children(&mut b);
    if kids.iter().any(|c| c.0 >= 225) {
        return None;
    }
    let mut v: Vec<(usize, Option<ThreatKind>, u32)> = kids;
    // 初期証明数の小さい(有望な)順。同点は元の並び(静的な有望度)
    v.sort_by_key(|c| c.2);
    Some(v.into_iter().map(|c| (c.0, c.1)).collect())
}

/// 正解の初手 `exclude` 以外の初手から詰みを探す。`on_found` は余詰が見つかるたびに呼ばれ、
/// `on_progress` は1手読み終えるたびに途中経過を受け取る。
#[allow(clippy::too_many_arguments)]
pub fn find_alternatives(
    pos: &Position,
    attacker: Stone,
    exclude: &[usize],
    opt: &SolveOptions,
    aopt: &AltOptions,
    cancel: Arc<AtomicBool>,
    on_found: impl Fn(&AltFound) + Sync,
    on_progress: impl Fn(&AltSummary) + Sync,
) -> AltSummary {
    let t0 = Instant::now();
    let deadline = t0 + aopt.time_limit;
    let c = |p: usize| Coord::from_index(p).unwrap();
    let Some(cands) = root_candidates(pos, attacker, opt, cancel.clone()) else {
        return AltSummary {
            vcf_position: true,
            complete: true,
            elapsed: t0.elapsed(),
            ..Default::default()
        };
    };
    let cands: Vec<(usize, Option<ThreatKind>)> = cands
        .into_iter()
        .filter(|(m, _)| !exclude.contains(m))
        .collect();
    let summary = Mutex::new(AltSummary {
        candidates: cands.len(),
        ..Default::default()
    });
    // まだ決着していない候補
    let mut pool: Vec<(usize, Option<ThreatKind>)> = cands;
    let cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let width = aopt.threads.unwrap_or(cores).max(1);
    let mut slice = aopt.first_slice.max(Duration::from_millis(100));
    while !pool.is_empty() && Instant::now() < deadline && !cancel.load(Ordering::Relaxed) {
        let next = AtomicUsize::new(0);
        let settled: Mutex<Vec<usize>> = Mutex::new(Vec::new());
        let pool_ref = &pool;
        std::thread::scope(|sc| {
            for _ in 0..width.min(pool_ref.len()) {
                let (next, settled, summary, on_found, on_progress, cancel) =
                    (&next, &settled, &summary, &on_found, &on_progress, &cancel);
                sc.spawn(move || loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&(m, kind)) = pool_ref.get(i) else {
                        break;
                    };
                    let left = deadline.saturating_duration_since(Instant::now());
                    if left.is_zero() || cancel.load(Ordering::Relaxed) {
                        break;
                    }
                    let t = slice.min(left);
                    let o = SolveOptions {
                        time_limit: t,
                        root_moves: Some(vec![m]),
                        heuristic: None,
                        verify: true,
                        // 短い持ち時間で大きな置換表を確保し直すと遅いので、持ち時間に合わせる
                        tt_entries_log2: if t < Duration::from_secs(2) {
                            18
                        } else if t < Duration::from_secs(8) {
                            20
                        } else {
                            opt.tt_entries_log2
                        },
                        ..opt.clone()
                    };
                    let r = solve_vct(pos, attacker, &o, cancel.clone());
                    let mut s = summary.lock().unwrap();
                    match r.status {
                        VctStatus::Proven => {
                            settled.lock().unwrap().push(m);
                            let pure = r.proof.as_ref().is_some_and(is_pure_vcf);
                            if pure {
                                s.vcf_only.push(c(m));
                            } else {
                                let f = AltFound {
                                    mv: c(m),
                                    kind,
                                    result: r,
                                };
                                on_found(&f);
                                s.found.push(f);
                            }
                        }
                        VctStatus::NotFound if r.stats.unsure == 0 => {
                            settled.lock().unwrap().push(m);
                            s.refuted.push(c(m));
                        }
                        _ => {}
                    }
                    s.elapsed = t0.elapsed();
                    on_progress(&s);
                });
            }
        });
        let done = settled.into_inner().unwrap();
        pool.retain(|(m, _)| !done.contains(m));
        slice = slice.saturating_mul(4);
    }
    let mut s = summary.into_inner().unwrap();
    s.unresolved = pool.iter().map(|&(m, _)| c(m)).collect();
    s.complete = pool.is_empty();
    s.cancelled = cancel.load(Ordering::Relaxed);
    s.elapsed = t0.elapsed();
    s
}

/// 正解手順に沿った余詰検索の1段(攻め側の手番1つ)。
#[derive(Clone, Debug)]
pub struct AltStep {
    /// 正解手順の何手目か(0 から。攻め側の手)
    pub index: usize,
    /// その局面での正解の手
    pub answer: Coord,
    pub summary: AltSummary,
}

/// 正解手順 `line`(攻め・受けの交互、攻め側の手から)に沿って、攻め側の手番ごとに余詰検索をする。
/// 1手番あたり `per_step` まで。局面に VCF が現れたら(以降は VCF なので)終える。
/// `on_step` は各手番の検索が終わるたびに、`on_progress` は検索の途中経過を(段の番号と)受け取る。
#[allow(clippy::too_many_arguments)]
pub fn along_line(
    pos: &Position,
    attacker: Stone,
    line: &[Coord],
    opt: &SolveOptions,
    per_step: &AltOptions,
    cancel: Arc<AtomicBool>,
    on_step: impl Fn(&AltStep),
    on_progress: impl Fn(usize, Coord, &AltSummary) + Sync,
) -> Vec<AltStep> {
    along_line_limit(pos, attacker, line, opt, per_step, None, cancel, on_step, on_progress)
}

/// `along_line` に攻め側手番の上限 `max_steps`(例: Some(2) なら初手と次の攻め手まで)を付けた版。
#[allow(clippy::too_many_arguments)]
pub fn along_line_limit(
    pos: &Position,
    attacker: Stone,
    line: &[Coord],
    opt: &SolveOptions,
    per_step: &AltOptions,
    max_steps: Option<usize>,
    cancel: Arc<AtomicBool>,
    on_step: impl Fn(&AltStep),
    on_progress: impl Fn(usize, Coord, &AltSummary) + Sync,
) -> Vec<AltStep> {
    let mut g = match Game::from_position(Position::new(
        pos.board().clone(),
        attacker,
        RuleSpec::Renju,
        PlayContext::FreePlay,
    )) {
        Ok(g) => g,
        Err(_) => return vec![],
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < line.len() && !cancel.load(Ordering::Relaxed) {
        if max_steps.is_some_and(|lim| out.len() >= lim) {
            break;
        }
        let answer = line[i];
        let here = g.position().clone();
        let summary = find_alternatives(
            &here,
            attacker,
            &[answer.index()],
            opt,
            per_step,
            cancel.clone(),
            |_| {},
            |s| on_progress(i, answer, s),
        );
        let vcf = summary.vcf_position;
        let step = AltStep {
            index: i,
            answer,
            summary,
        };
        on_step(&step);
        out.push(step);
        if vcf {
            break;
        }
        // 正解の手と、それへの受けを打って次の攻め側の手番へ
        if g.play(answer).is_err() {
            break;
        }
        match line.get(i + 1) {
            Some(&d) => {
                if g.play(d).is_err() {
                    break;
                }
            }
            None => break,
        }
        i += 2;
    }
    out
}
