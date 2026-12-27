//! primla 探索コア。設計は docs/DESIGN.md を正とする。

pub mod alternatives;
pub mod bitpat;
pub mod board;
pub mod dfpn;
pub mod defence;
pub mod defopt;
pub mod fasthash;
pub mod forbidden;
pub mod geom;
pub mod minimize;
pub mod pattern;
pub mod proof;
pub mod respond;
pub use renju_core;
pub mod threat;
pub mod tss;
pub mod tt;
pub mod vcf;
pub mod verify;

pub use board::{Board, Color};
pub use dfpn::{Guide, GuideRef, Heuristic, SearchObserver, SolveOptions, Stats};
pub use alternatives::{
    along_line, along_line_limit, find_alternatives, AltFound, AltOptions, AltStep, AltSummary,
};
pub use minimize::{minimize, MinimizeInfo, MinimizeOptions};
pub use proof::{AndProof, OrProof, ProofTree};
pub use threat::ThreatKind;

use renju_core::{Coord, Position, Stone};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use std::time::Instant;
use vcf::Finish;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VctStatus {
    Proven,
    /// 高速判定モードで詰みと判断(枝刈りしているので証明ではない)。
    Likely,
    /// この生成規則・時間内で VCT を発見できず(不詰の証明ではない, §5.5)。
    NotFound,
    Timeout,
    Cancelled,
    VerifyFailed,
}

#[derive(Clone, Debug)]
pub struct VctResult {
    pub status: VctStatus,
    pub attacker: Stone,
    /// 主手順。防御側の手は None。
    pub main_line: Vec<(Coord, Stone, Option<ThreatKind>)>,
    pub proof: Option<ProofTree>,
    pub stats: Stats,
    pub verify_error: Option<verify::VerifyError>,
    /// 同時実行(solve_vct_portfolio)で答えを出した探索の名前。単独の探索では空。
    pub strategy: &'static str,
    /// 最短化モードの結果(最短化しなかった・できなかったときは None)。
    pub minimize: Option<MinimizeInfo>,
}

/// renju-core の局面から VCF を探す(§6)。元の Position は変更しない。
pub fn solve_vcf(pos: &Position, attacker: Stone, budget: u32) -> vcf::VcfResult {
    let mut b = Board::from_core(pos.board());
    vcf::Vcf::new().search(&mut b, attacker.into(), budget as u64)
}

/// 攻め側が m に打つ手の分類(§0.1)。脅しでなければ None。
pub fn classify(pos: &Position, attacker: Stone, m: Coord) -> Option<ThreatKind> {
    let mut b = Board::from_core(pos.board());
    let a: Color = attacker.into();
    if !b.is_empty(m.index()) {
        return None;
    }
    if a == Color::Black && forbidden::core_forbidden(&b, m.index()).is_some() {
        return None;
    }
    let mut v = vcf::Vcf::new();
    match threat::classify(&mut b, a, m.index(), &mut v, 1_000_000) {
        threat::Classified::Threat(k, _) => Some(k),
        _ => None,
    }
}

/// 枝刈りモードの第1段: AND節点も絞った短時間探索で攻め手順のヒントを拾う。
fn prune_hint_probe(
    pos: &Position,
    attacker: Stone,
    opt: &SolveOptions,
    cancel: Arc<AtomicBool>,
) -> Option<(Vec<usize>, u32)> {
    if opt.heuristic.is_some()
        || opt.hint_moves.is_some()
        || opt.time_limit < std::time::Duration::from_millis(500)
        || std::env::var_os("VCT_NO_PRUNE_HINT").is_some()
    {
        return None;
    }
    let probe_limit = (opt.time_limit / 10).clamp(
        std::time::Duration::from_millis(200),
        std::time::Duration::from_millis(1500),
    );
    let probe_opt = SolveOptions {
        time_limit: probe_limit,
        tt_entries_log2: 18,
        verify: false,
        prune: true,
        defer_all_fours: true,
        heuristic: Some(Heuristic {
            or_k: 0,
            and_k: 3,
            and_four_k: 1,
        }),
        observer: None,
        ..opt.clone()
    };
    let r1 = solve_vct(pos, attacker, &probe_opt, cancel);
    if r1.status != VctStatus::Likely {
        return None;
    }
    let mut hints: Vec<usize> = r1
        .main_line
        .iter()
        .filter(|(_, s, _)| *s == attacker)
        .map(|(c, _, _)| c.index())
        .collect();
    hints.sort_unstable();
    hints.dedup();
    (!hints.is_empty()).then(|| (hints, weighted_len(&r1)))
}

/// 攻め側 attacker の VCT を探す(§5)。元の Position は変更しない。
pub fn solve_vct(
    pos: &Position,
    attacker: Stone,
    opt: &SolveOptions,
    cancel: Arc<AtomicBool>,
) -> VctResult {
    let prune = opt.prune || std::env::var_os("VCT_PRUNE").is_some();
    solve_vct_with_prune(pos, attacker, opt, prune, cancel)
}

fn solve_vct_with_prune(
    pos: &Position,
    attacker: Stone,
    opt: &SolveOptions,
    prune: bool,
    cancel: Arc<AtomicBool>,
) -> VctResult {
    let mut b = Board::from_core(pos.board());
    let mut s = dfpn::Solver::new_with_prune(attacker.into(), opt.clone(), prune, cancel.clone());
    let started = Instant::now();
    let outcome = s.solve(&mut b);
    let mut res = VctResult {
        status: match outcome {
            dfpn::Outcome::Proven if opt.heuristic.is_some() => VctStatus::Likely,
            dfpn::Outcome::Proven => VctStatus::Proven,
            dfpn::Outcome::Disproven => VctStatus::NotFound,
            dfpn::Outcome::Timeout => VctStatus::Timeout,
            dfpn::Outcome::Cancelled => VctStatus::Cancelled,
        },
        attacker,
        main_line: vec![],
        proof: None,
        stats: s.stats.clone(),
        verify_error: None,
        strategy: "",
        minimize: None,
    };
    if outcome != dfpn::Outcome::Proven {
        return res;
    }
    s.prepare_extraction();
    let proof = s.extract_or(&mut b, 0);
    if let Some(outcome) = s.extraction_abort() {
        res.status = if outcome == dfpn::Outcome::Cancelled {
            VctStatus::Cancelled
        } else {
            VctStatus::Timeout
        };
        return res;
    }
    let Some(proof) = proof else {
        res.status = VctStatus::VerifyFailed;
        res.verify_error = Some(verify::VerifyError {
            message: "proof extraction failed".into(),
            cells: pos.board().cells().to_vec(),
        });
        return res;
    };
    let mut continuations = None;
    if opt.verify && opt.heuristic.is_none() {
        let t = Instant::now();
        // 探索、抽出、検証で同じ時間枠を使う。
        let allow = opt.time_limit.saturating_sub(started.elapsed());
        let mut v = verify::Verifier::new(attacker, opt.vcf_budget as u64 * 10)
            .with_limits(t + allow, cancel.clone());
        if let Err(e) = v.verify(pos.board(), &proof) {
            if v.aborted {
                res.status = if cancel.load(std::sync::atomic::Ordering::Relaxed) {
                    VctStatus::Cancelled
                } else {
                    VctStatus::Timeout
                };
                res.stats.verify_elapsed = t.elapsed();
                return res;
            }
            res.status = VctStatus::VerifyFailed;
            res.verify_error = Some(e);
        }
        if std::env::var_os("VCT_TRACE").is_some() {
            eprintln!(
                "verify: vcf_checks={} search={:?} replay={:?} replay_moves={} proof_size={}",
                v.vcf_checks,
                v.t_search,
                v.t_replay,
                v.replay_moves,
                proof.size()
            );
        }
        res.stats.verify_elapsed = t.elapsed();
        continuations = Some(v.continuations);
    }
    res.main_line = if res.status == VctStatus::VerifyFailed {
        main_line(&proof, attacker)
    } else {
        main_line_at(pos.board(), &proof, attacker, continuations.as_ref())
    };
    res.stats.nodes = s.stats.nodes;
    res.proof = Some(proof);
    res
}

/// 主手順: 各AND節点で、攻め側の残り手数が最も長い防御を選んで辿る。
pub fn main_line(proof: &OrProof, a: Stone) -> Vec<(Coord, Stone, Option<ThreatKind>)> {
    main_line_impl(proof, a, None, None)
}

pub(crate) fn main_line_at(
    board: &renju_core::Board, proof: &OrProof, a: Stone,
    continuations: Option<&verify::Continuations>,
) -> Vec<(Coord, Stone, Option<ThreatKind>)> {
    let start = Board::from_core(board);
    let mut line = main_line_impl(proof, a, Some(start.clone()), continuations);
    // 黒が禁手で四を止める手(四四の止め点の選び方)を直す
    defence::fix_forbidden_blocks(&start, a, &mut line);
    line
}

fn main_line_impl(
    proof: &OrProof, a: Stone, mut board: Option<Board>, continuations: Option<&verify::Continuations>,
) -> Vec<(Coord, Stone, Option<ThreatKind>)> {
    let c = |p: usize| Coord::from_index(p).unwrap();
    let d = a.other();
    let mut out = Vec::new();
    let mut cur = proof;
    loop {
        match cur {
            OrProof::Vcf(l) => {
                append_vcf(&mut out, l, a);
                return out;
            }
            OrProof::Move { mv, kind, replies } => {
                out.push((c(*mv), a, Some(*kind)));
                if let Some(b) = &mut board {
                    b.play(*mv, a.into());
                }
                match replies {
                    AndProof::Win(f) => {
                        push_finish(&mut out, f, a);
                        return out;
                    }
                    AndProof::Replies(v) => {
                        let Some((dd, sub)) = v.iter().max_by_key(|(_, o)| o.depth()) else {
                            if let Some(b) = &mut board {
                                // どの受けも VCF で負ける: いちばん粘る受け(VCF の筋を止める点を優先)
                                let found = defence::best_resistance(b, a, std::time::Duration::from_millis(1500))
                                    .or_else(|| continuations.and_then(|lines| lines.get(b.cells()).cloned()))
                                    .or_else(|| defence::implicit_reply(b, a));
                                if let Some((reply, line)) = found {
                                    out.push((reply, d, None));
                                    append_vcf(&mut out, &line, a);
                                }
                            }
                            return out;
                        };
                        out.push((c(*dd), d, None));
                        if let Some(b) = &mut board {
                            b.play(*dd, d.into());
                        }
                        cur = sub;
                    }
                }
            }
        }
    }
}

fn append_vcf(out: &mut Vec<(Coord, Stone, Option<ThreatKind>)>, line: &vcf::VcfLine, a: Stone) {
    for (i, &m) in line.moves.iter().enumerate() {
        let c = Coord::from_index(m).unwrap();
        if i % 2 == 0 {
            out.push((c, a, Some(ThreatKind::Four)));
        } else {
            out.push((c, a.other(), None));
        }
    }
    push_finish(out, &line.finish, a);
}

#[cfg(test)]
#[test]
fn main_line_continues_through_implicit_defence_to_five() {
    use renju_core::{Game, MoveEffect, PlayContext, RuleSpec};
    let mut board = Board::new();
    for label in ["H8", "I8", "J8"] {
        board.play(Coord::parse_label(label).unwrap().index(), Color::Black);
    }
    let board = board.to_core();
    let proof = OrProof::Move {
        mv: Coord::parse_label("K8").unwrap().index(),
        kind: ThreatKind::Four,
        replies: AndProof::Replies(Vec::new().into()),
    };
    let mut verifier = verify::Verifier::new(Stone::Black, 200_000);
    verifier.verify(&board, &proof).unwrap();
    let line = main_line_at(&board, &proof, Stone::Black, Some(&verifier.continuations));
    assert_eq!(line.len(), 3);
    let position = Position::new(board, Stone::Black, RuleSpec::Renju, PlayContext::FreePlay);
    let mut game = Game::from_position(position).unwrap();
    for &(coord, _, _) in &line[..2] {
        assert_eq!(game.play(coord).unwrap(), MoveEffect::Continue);
    }
    assert_eq!(game.play(line[2].0).unwrap(), MoveEffect::Win { winner: Stone::Black });
}

/// 時間を区切った VCF。見つかったら残り時間で攻め側の手数が最も少ない VCF を探し直す(見つからなければ最初の VCF)。
/// 返り値は (結果, 手順(攻め・受けの交互、最後は五))。
pub fn solve_vcf_timed(
    pos: &Position,
    attacker: Stone,
    deadline: std::time::Instant,
    cancel: std::sync::Arc<std::sync::atomic::AtomicBool>,
) -> (vcf::VcfResult, Vec<(Coord, Stone, Option<ThreatKind>)>) {
    let mut b = Board::from_core(pos.board());
    let mut v = vcf::Vcf::with_table(20);
    v.set_limits(deadline, cancel.clone());
    let r = v.search(&mut b, attacker.into(), u64::MAX);
    let mut best = match &r {
        vcf::VcfResult::Found(l) => l.clone(),
        _ => return (r, vec![]),
    };
    let mut s = vcf::Vcf::with_table(16);
    s.set_limits(deadline, cancel);
    if let vcf::VcfResult::Found(l) = s.shortest(&mut b, attacker.into(), u64::MAX, best.attacker_moves()) {
        if l.attacker_moves() < best.attacker_moves() {
            best = l;
        }
    }
    let mut out = Vec::new();
    append_vcf(&mut out, &best, attacker);
    (vcf::VcfResult::Found(best), out)
}

fn push_finish(out: &mut Vec<(Coord, Stone, Option<ThreatKind>)>, f: &Finish, a: Stone) {
    let c = |p: usize| Coord::from_index(p).unwrap();
    match f {
        Finish::Five(p) => out.push((c(*p), a, None)),
        Finish::DoubleFour(ps) => {
            out.push((c(ps[0]), a.other(), None));
            out.push((c(ps[1]), a, None));
        }
        Finish::ForbiddenStop(_) => {}
    }
}

/// 二段構え: 第1段の高速判定(枝刈り, `stage1` 秒まで)で初手と「詰みの見込み」を出し、
/// 第2段でその初手を固定して検証付きの証明を作る。証明できなければ全候補で探索する。
/// `on_stage1` は第1段の結果(見込み)を受け取る。
pub fn solve_vct_two_stage(
    pos: &Position,
    attacker: Stone,
    opt: &SolveOptions,
    stage1: std::time::Duration,
    cancel: Arc<AtomicBool>,
    mut on_stage1: impl FnMut(&VctResult),
) -> VctResult {
    let t0 = Instant::now();
    let r1 = stage1_probe(pos, attacker, opt, stage1, cancel.clone());
    on_stage1(&r1);
    let remaining = |o: &SolveOptions| o.time_limit.saturating_sub(t0.elapsed());
    let mut o2 = opt.clone();
    o2.heuristic = None;
    if r1.status == VctStatus::Likely {
        if let Some((first, _, _)) = r1.main_line.first() {
            o2.root_moves = Some(vec![first.index()]);
            // 見込みが誤判定のこともあるので、持ち時間の4割までに留める(残りで全体の証明)
            o2.time_limit = remaining(opt).mul_f64(0.4);
            let r2 = solve_vct(pos, attacker, &o2, cancel.clone());
            if r2.status == VctStatus::Proven {
                return r2;
            }
        }
    }
    // 見込みが外れた(または出なかった): 全候補で証明を探す
    o2.root_moves = opt.root_moves.clone();
    o2.time_limit = remaining(opt);
    solve_vct(pos, attacker, &o2, cancel)
}

/// 第1段: 初手の候補(脅し)を有望な順に1手ずつ固定し、枝刈り付き(防御側の四ノビは制限なし)で
/// 短時間だけ判定する。最初に「見込み」が立った手を返す。立たなければ持ち時間を増やして繰り返す。
/// (全体を一度に枝刈り探索すると、正解でない手に迷い込んで誤判定しやすいため)
fn stage1_probe(
    pos: &Position,
    attacker: Stone,
    opt: &SolveOptions,
    limit: std::time::Duration,
    cancel: Arc<AtomicBool>,
) -> VctResult {
    use std::time::Duration;
    let t0 = Instant::now();
    let h = opt.heuristic.unwrap_or(Heuristic {
        or_k: 8,
        and_k: 3,
        and_four_k: 9,
    });
    let mut base = opt.clone();
    base.heuristic = Some(h);
    base.tt_entries_log2 = 18;
    base.verify = false;
    // 根の候補: 指定があればそれ、なければ全候補を分類して有望な順
    let roots: Vec<usize> = match &opt.root_moves {
        Some(r) => r.clone(),
        None => {
            let mut b = Board::from_core(pos.board());
            let mut s = dfpn::Solver::new(attacker.into(), base.clone(), cancel.clone());
            s.debug_or_children(&mut b)
                .into_iter()
                .map(|c| c.0)
                .filter(|&m| m < 225)
                .collect()
        }
    };
    let mut last = None;
    for per in [0.3f64, 1.5, 6.0] {
        for &m in &roots {
            let left = limit.saturating_sub(t0.elapsed());
            if left.is_zero() || cancel.load(std::sync::atomic::Ordering::Relaxed) {
                break;
            }
            let mut o = base.clone();
            o.root_moves = Some(vec![m]);
            o.time_limit = Duration::from_secs_f64(per).min(left);
            let r = solve_vct(pos, attacker, &o, cancel.clone());
            if r.status == VctStatus::Likely {
                let mut r = r;
                r.stats.elapsed = t0.elapsed();
                return r;
            }
            last = Some(r);
        }
    }
    let mut r = last.unwrap_or_else(|| {
        solve_vct(
            pos,
            attacker,
            &SolveOptions {
                time_limit: Duration::ZERO,
                ..base
            },
            cancel,
        )
    });
    r.status = VctStatus::Timeout;
    r.stats.elapsed = t0.elapsed();
    r
}

/// 攻め側の手数から、重み付きの手数上限(四=1、他=2)の開始値を見積もる(四と他の中間)。
pub fn cap_for_depth(attacker_moves: u32) -> u32 {
    (attacker_moves * 3).div_ceil(2).max(1)
}

/// 攻め側の手数の最大値を、重み付きの上限に換算する(全部が四以外でも取りこぼさない側: 2倍)。
pub fn max_cap_for_depth(attacker_moves: u32) -> u32 {
    (attacker_moves * 2).max(1)
}

/// M値(両者の手を数えた手数)を攻め側の手数に直す。
pub fn attacker_moves_from_m(m: u32) -> u32 {
    m.div_ceil(2)
}

/// 主手順の重み付き手数(四=1、他の脅し=2)。
fn weighted_len(r: &VctResult) -> u32 {
    r.main_line
        .iter()
        .filter_map(|(_, _, k)| *k)
        .map(|k| if k == ThreatKind::Four { 1 } else { 2 })
        .sum()
}

/// 同時実行で走らせる探索。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    /// 証明のみ(手数上限を開始深度から1つずつ広げる)。短い詰みに強い
    Proof,
    /// 深読み(手数上限を深さの見込みから始める)。浅い段の反証を飛ばすので長い詰みに強い
    Deep,
    /// 予測(高速判定で初手と読み筋の長さを見込み、その初手で証明する)
    Predict,
    /// 脅威空間探索(全受けを同時に置く仮定で候補手順を探し、その初手で証明する。手順の手は先に読む)
    Tss,
}

impl Strategy {
    pub fn name(self) -> &'static str {
        match self {
            Strategy::Proof => "proof",
            Strategy::Deep => "deep",
            Strategy::Predict => "predict",
            Strategy::Tss => "tss",
        }
    }
    /// コア数に合わせた既定の組み合わせ(同じ CPU を奪い合って遅くならないように)。
    pub fn default_set(cores: usize, has_hint: bool) -> Vec<Strategy> {
        match cores {
            0 | 1 => vec![if has_hint {
                Strategy::Deep
            } else {
                Strategy::Proof
            }],
            // 既定は証明のみ+深読み(深読みは無駄な四ノビを後回し)。予測(第1段の高速判定)と TSS は
            // --strategies で明示したときだけ走らせる
            _ => vec![Strategy::Proof, Strategy::Deep],
        }
    }
}

/// 同時実行の設定。深さはすべて攻め側の手数(M値なら attacker_moves_from_m で換算)。
#[derive(Clone, Debug, Default)]
pub struct PortfolioOptions {
    /// 深読み担当が上限を広げ始める深さ(見込み)。None なら 10 手相当から。
    pub start_depth: Option<u32>,
    /// 全担当に共通の最大深さ。None なら制限なし(max_attacker_moves)。
    pub max_depth: Option<u32>,
    /// 予測担当の第1段(高速判定)の持ち時間。None なら制限時間の1/3(0.5〜15秒)。
    pub stage1: Option<std::time::Duration>,
    /// 走らせる探索。None ならコア数に合わせて自動(Strategy::default_set)。
    pub strategies: Option<Vec<Strategy>>,
}

/// 複数の探索を同時に走らせ、最初に検証済みの証明を出したものを採用する(各担当は Strategy を参照)。
/// 「発見できず」は、全候補を最大深さまで読み切る担当(証明のみ・深読み)の結果だけを採用する。
pub fn solve_vct_portfolio(
    pos: &Position,
    attacker: Stone,
    opt: &SolveOptions,
    p: &PortfolioOptions,
    cancel: Arc<AtomicBool>,
    on_stage1: impl FnMut(&VctResult) + Send,
) -> VctResult {
    use std::sync::atomic::Ordering;
    use std::sync::Mutex;
    use std::time::Duration;
    let t0 = Instant::now();
    let cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let set = p
        .strategies
        .clone()
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| Strategy::default_set(cores, p.start_depth.is_some()));
    let mut base = opt.clone();
    base.heuristic = None;
    if let Some(m) = p.max_depth {
        base.max_cap = Some(max_cap_for_depth(m));
    }
    let max_cap = base.max_cap.unwrap_or(base.max_attacker_moves as u32 * 2);
    let stop = Arc::new(AtomicBool::new(false));
    let winner: Mutex<Option<VctResult>> = Mutex::new(None);
    let complete: Mutex<Option<VctResult>> = Mutex::new(None);
    let last: Mutex<Option<VctResult>> = Mutex::new(None);
    let running = std::sync::atomic::AtomicUsize::new(set.len());
    // 担当が終わったことを中止の見張りへ知らせる(見張りの眠りの残りを待たずに返すため)
    let ended = (Mutex::new(()), std::sync::Condvar::new());
    let finish = |r: VctResult, s: Strategy| {
        let mut r = r;
        r.strategy = s.name();
        match r.status {
            VctStatus::Proven => {
                let mut w = winner.lock().unwrap();
                if w.is_none() {
                    *w = Some(r);
                    stop.store(true, Ordering::Relaxed);
                }
            }
            // 全候補を読み切った「発見できず」: 他の探索も止める
            // (予測・TSS は初手を限定しているので、その「発見できず」は全体の結論ではない)
            VctStatus::NotFound if s != Strategy::Predict && s != Strategy::Tss => {
                *complete.lock().unwrap() = Some(r);
                stop.store(true, Ordering::Relaxed);
            }
            _ => {
                let mut l = last.lock().unwrap();
                if l.is_none() || s == Strategy::Proof {
                    *l = Some(r);
                }
            }
        }
    };
    let deep_cap = p.start_depth.map(cap_for_depth).unwrap_or(14).min(max_cap);
    let stage1 = p.stage1.unwrap_or_else(|| {
        (opt.time_limit / 3).clamp(Duration::from_millis(500), Duration::from_secs(15))
    });
    let on_stage1 = Mutex::new(on_stage1);
    std::thread::scope(|sc| {
        // 利用者の中止を全探索へ伝える
        sc.spawn(|| {
            let mut guard = ended.0.lock().unwrap();
            while running.load(Ordering::Relaxed) > 0 && !stop.load(Ordering::Relaxed) {
                if cancel.load(Ordering::Relaxed) {
                    stop.store(true, Ordering::Relaxed);
                }
                guard = ended.1.wait_timeout(guard, Duration::from_millis(20)).unwrap().0;
            }
        });
        for &st in &set {
            let (base, stop, finish, on_stage1, running, ended) =
                (&base, &stop, &finish, &on_stage1, &running, &ended);
            sc.spawn(move || {
                let use_prune = base.prune || std::env::var_os("VCT_PRUNE").is_some();
                match st {
                    Strategy::Proof => {
                        let r = solve_vct_with_prune(pos, attacker, base, use_prune, stop.clone());
                        // 枝刈りON(opt.prune または VCT_PRUNE=1)の NotFound は見落としの可能性があるため、
                        // 残り時間で確実に非枝刈り(prune=false)へフォールバックする
                        if use_prune
                            && r.status == VctStatus::NotFound
                            && !stop.load(Ordering::Relaxed)
                        {
                            let left = base.time_limit.saturating_sub(t0.elapsed());
                            if !left.is_zero() {
                                let fb = SolveOptions {
                                    prune: false,
                                    time_limit: left,
                                    ..base.clone()
                                };
                                finish(
                                    solve_vct_with_prune(pos, attacker, &fb, false, stop.clone()),
                                    st,
                                );
                            } else {
                                finish(r, st);
                            }
                        } else {
                            finish(r, st);
                        }
                    }
                    Strategy::Deep => {
                        // 深読みは証明を見つける担当なので、四ノビをすべて後回しにし、
                        // Proof(浅い cap=6〜, defer_all_fours=false)と cap=14 以降も方針を分離する。
                        // 枝刈り ON 時は第1段の強枝刈りでヒント手順を拾ってから証明へ渡す(Proof 担当はヒントなしで並走)。
                        let hint_info = if use_prune {
                            prune_hint_probe(pos, attacker, base, stop.clone())
                        } else {
                            None
                        };
                        let o = match hint_info {
                            Some((hints, _)) => SolveOptions {
                                start_cap: Some(deep_cap),
                                defer_all_fours: true,
                                hint_moves: Some(hints),
                                time_limit: base.time_limit.saturating_sub(t0.elapsed()),
                                ..base.clone()
                            },
                            None => SolveOptions {
                                start_cap: Some(deep_cap),
                                defer_all_fours: true,
                                time_limit: base.time_limit.saturating_sub(t0.elapsed()),
                                ..base.clone()
                            },
                        };
                        let r = solve_vct_with_prune(pos, attacker, &o, use_prune, stop.clone());
                        // 枝刈りONの NotFound は真の不詰ではないため、残り時間で確実に非枝刈りへフォールバック
                        if use_prune
                            && r.status == VctStatus::NotFound
                            && !stop.load(Ordering::Relaxed)
                        {
                            let left = base.time_limit.saturating_sub(t0.elapsed());
                            if !left.is_zero() {
                                let fb = SolveOptions {
                                    prune: false,
                                    start_cap: Some(deep_cap),
                                    defer_all_fours: true,
                                    hint_moves: None,
                                    time_limit: left,
                                    ..base.clone()
                                };
                                finish(
                                    solve_vct_with_prune(pos, attacker, &fb, false, stop.clone()),
                                    st,
                                );
                            } else {
                                finish(r, st);
                            }
                        } else {
                            finish(r, st);
                        }
                    }
                    Strategy::Tss => {
                        let mut b = Board::from_core(pos.board());
                        let to = tss::TssOptions {
                            time_limit: (base.time_limit / 4)
                                .clamp(Duration::from_millis(500), Duration::from_secs(10)),
                            ..Default::default()
                        };
                        if let Some(t) = tss::tss(&mut b, attacker.into(), &to, stop) {
                            // 既定: 初手を固定せず、手順の手を先に読む深読み。
                            // VCT_TSSROOT を付けると TSS の初手に固定する(比較用)
                            let fix = std::env::var_os("VCT_TSSROOT").is_some();
                            let o = SolveOptions {
                                root_moves: fix.then(|| vec![t.moves[0].0]),
                                hint_moves: Some(t.attacker_moves()),
                                start_cap: Some(if fix {
                                    t.weighted_len().clamp(1, max_cap)
                                } else {
                                    deep_cap.max(t.weighted_len()).min(max_cap)
                                }),
                                defer_all_fours: true,
                                time_limit: base.time_limit.saturating_sub(t0.elapsed()),
                                ..base.clone()
                            };
                            finish(solve_vct(pos, attacker, &o, stop.clone()), st);
                        }
                    }
                    Strategy::Predict => {
                        let r1 = stage1_probe(pos, attacker, base, stage1, stop.clone());
                        (on_stage1.lock().unwrap())(&r1);
                        if r1.status == VctStatus::Likely {
                            if let Some((first, _, _)) = r1.main_line.first() {
                                let o = SolveOptions {
                                    root_moves: Some(vec![first.index()]),
                                    start_cap: Some(weighted_len(&r1).clamp(1, max_cap)),
                                    time_limit: base.time_limit.saturating_sub(t0.elapsed()),
                                    ..base.clone()
                                };
                                finish(solve_vct(pos, attacker, &o, stop.clone()), st);
                            }
                        }
                    }
                }
                running.fetch_sub(1, Ordering::Relaxed);
                // 見張りが数を見てから眠るまでの間に知らせてしまわないよう、鍵を取ってから起こす
                drop(ended.0.lock().unwrap());
                ended.1.notify_all();
            });
        }
    });
    let mut r = winner
        .into_inner()
        .unwrap()
        .or(complete.into_inner().unwrap())
        .or(last.into_inner().unwrap())
        .unwrap_or_else(|| {
            solve_vct(
                pos,
                attacker,
                &SolveOptions {
                    time_limit: Duration::ZERO,
                    ..base.clone()
                },
                Arc::new(AtomicBool::new(false)),
            )
        });
    if r.status != VctStatus::Proven && cancel.load(Ordering::Relaxed) {
        r.status = VctStatus::Cancelled;
    }
    r.stats.elapsed = t0.elapsed();
    r
}
