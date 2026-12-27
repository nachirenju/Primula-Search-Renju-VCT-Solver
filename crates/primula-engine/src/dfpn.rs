//! VCT 探索(df-pn+, §5)。OR節点 = 攻め側の手番、AND節点 = 防御側の手番。

use crate::board::{Board, Color};
use crate::fasthash::FastMap;
use crate::forbidden::ForbiddenCache;
use crate::geom::{geom, xy, CELLS, NO_LINE};
use crate::pattern::{extra_flags4, flags4, CLOSED_TWO, FOUR, FOUR2, OPEN_TWO, SLEEP_THREE, THREE};
use crate::proof::{AndProof, OrProof};
use crate::threat::{candidates, classify, classify_with, Classified, ThreatKind};
use crate::tt::{Tt, INF, PN_MAX};
use crate::vcf::{five_points_all, Finish, Vcf, VcfLine, VcfResult};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// 探索の手の並べ方を外から提案する（たとえば連珠エンジンの評価関数や VCT の予測器）。
/// 並べ替えだけに使い、枝は刈らないので、証明・反証の正しさは変わらない（読む順番が変わるだけ）。
pub trait Guide: Send + Sync {
    /// OR 節点（攻め側の手番）で、攻め側の候補 `cands` の有望さ（大きいほど先に分類する）。None は提案なし。
    /// `cells` は 0 空・1 黒・2 白、`attacker` は攻め側（1 黒・2 白）
    fn attack(&self, cells: &[u8; CELLS], attacker: u8, cands: &[usize]) -> Option<Vec<f32>>;
    /// AND 節点（受け側の手番）で、受けの候補 `cands` の有望さ（大きいほど反証しやすいと見て先に読む）。None は提案なし
    fn defence(&self, cells: &[u8; CELLS], attacker: u8, cands: &[usize]) -> Option<Vec<f32>>;
}

/// `Guide` を SolveOptions に入れるための包み（Clone・Debug のため）
#[derive(Clone)]
pub struct GuideRef(pub Arc<dyn Guide>);

impl std::fmt::Debug for GuideRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("GuideRef")
    }
}

/// 現在の探索分岐を通知する。各手は (盤上の添字, 石の色: 1=黒・2=白)。
#[derive(Clone)]
pub struct SearchObserver(pub Arc<dyn Fn(Vec<(u8, u8)>) + Send + Sync>);

impl std::fmt::Debug for SearchObserver {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SearchObserver")
    }
}

#[derive(Clone, Debug)]
pub struct SolveOptions {
    pub time_limit: Duration,
    pub tt_entries_log2: u8,
    pub max_attacker_moves: u8,
    pub vcf_budget: u32,
    pub threat_vcf_budget: u32,
    /// 防御判定(受けた後に攻め側VCFがあるか)の予算。判定不能でも子として残し、
    /// 子の展開時に大きな予算で確かめるので小さくてよい
    pub defence_vcf_budget: u32,
    pub verify: bool,
    /// 1+ε trick の ε(§5.4.5)
    pub epsilon: f32,
    /// 初手を限定する(指定した手から勝てるかの判定用)。None なら全候補。
    /// 証明は必ずこの中の手から始まる。局面に別の手からの五や VCF があっても、それは使わない。
    pub root_moves: Option<Vec<usize>>,
    /// 高速判定モード(二段構えの第1段)。Some なら枝刈りする(証明にはならない)。
    pub heuristic: Option<Heuristic>,
    /// 手数上限(重み付き: 四=1、他の脅し=2)を最初からこの値で始める。None なら小さい値から。
    /// 証明のない浅い段の反証を飛ばせる(Quintet の最大深さ指定に相当)。
    pub start_cap: Option<u32>,
    /// 手数上限(重み付き)の最大値。None なら max_attacker_moves から決める。
    /// 指定した場合の「発見できず」は「この上限までに VCT はない」の意味。
    pub max_cap: Option<u32>,
    /// 防御側の四ノビをすべて後回しにする(上限の残りに関係なく)。証明を見つける側に寄せた設定で、
    /// 同時実行の深読み担当が使う。詰みのない局面の反証は遅くなる。環境変数 VCT_DEFERALL でも有効
    pub defer_all_fours: bool,
    /// 先に読む攻め側の手(TSS などで見つけた候補手順の手)。分類を先にし、初期証明数を 1 にする
    pub hint_moves: Option<Vec<usize>>,
    /// 手数上限の重みをすべて 1 にする(上限=VCF 以外の攻め手の数)。最短化モードが使う。
    /// 上限内の反証は「その手数以下の VCT はない」の意味になる
    pub unit_weights: bool,
    /// 手の並べ方の提案（None なら従来どおり静的な点数だけで並べる）。並べ替えだけで、証明の正しさは変わらない
    pub guide: Option<GuideRef>,
    /// 提案を使う深さ（根から攻め側の手数でこの値まで）。提案の計算は重いので浅い節点だけに使う
    pub guide_depth: u32,
    /// 攻め側(OR節点)の枝刈りを有効にする(防御側AND節点は刈らないため、見つけた証明は検証器を通る)。
    /// 見落としの可能性と引き換えに探索を高速化する。
    pub prune: bool,
    pub observer: Option<SearchObserver>,
}

/// 高速判定モードの枝刈り(Renjusolver の Move Count Prune に相当する考え方)。
#[derive(Clone, Copy, Debug)]
pub struct Heuristic {
    /// 根以外の OR 節点で読む脅しの数(有望な順)
    pub or_k: usize,
    /// AND 節点で読む受けの数(四ノビ以外。受けた後の攻め側の火力が小さい順)
    pub and_k: usize,
    /// AND 節点で読む防御側の四ノビの数
    pub and_four_k: usize,
}

impl Default for Heuristic {
    fn default() -> Self {
        Heuristic {
            or_k: 8,
            and_k: 3,
            and_four_k: 1,
        }
    }
}

impl Default for SolveOptions {
    fn default() -> Self {
        SolveOptions {
            time_limit: Duration::from_secs(30),
            tt_entries_log2: 22,
            max_attacker_moves: 60,
            vcf_budget: 200_000,
            threat_vcf_budget: 100,
            defence_vcf_budget: std::env::var("VCT_DB")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(10),
            verify: true,
            epsilon: 0.125,
            root_moves: None,
            heuristic: None,
            start_cap: None,
            max_cap: None,
            defer_all_fours: false,
            hint_moves: None,
            unit_weights: false,
            guide: None,
            guide_depth: 2,
            prune: false,
            observer: None,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// 外からの提案（Guide）を使った回数と、その計算時間（マイクロ秒）
    pub guide_calls: u64,
    pub guide_us: u64,
    pub nodes: u64,
    pub expansions: u64,
    pub vcf_calls: u64,
    pub vcf_nodes: u64,
    pub tt_hits: u64,
    pub forbidden_core_calls: u64,
    pub elapsed: Duration,
    pub verify_elapsed: Duration,
    pub max_depth: u32,
    pub iterations: u32,
    pub zone_pruned: u64,
    /// 相手に VCF があり、間に合わないので分類せずに除いた攻め手の数
    pub counter_pruned: u64,
    pub line_fast: u64,
    pub sim_tries: u64,
    pub sim_success: u64,
    pub extra_hits: u64,
    pub max_pn: u32,
    pub max_dn: u32,
    pub vcf_tally: [[u64; 2]; 3],
    /// 呼び出し箇所ごとの VCF ノード数: [OR節点のVCF, 脅し分類, ANDの相手VCF, ANDのパス後VCF, 防御判定]
    pub site_nodes: [u64; 5],
    pub or_exp: u64,
    pub or_cands: u64,
    pub or_kids: u64,
    pub and_exp: u64,
    pub and_cands: u64,
    /// 防御候補のうち着手前に除外できた数と、実際に分類した数。
    pub defence_prefiltered: u64,
    pub defence_classified: u64,
    /// 未分類の受けを残したまま反証できた AND 節点の数。
    pub deferred_defences_refuted: u64,
    pub and_kids: u64,
    /// VCF の予算切れのまま反証として扱った回数(0 でなければ「発見できず」は確定ではない)
    pub unsure: u64,
    /// 予算を増やした読み直しで脅しと分かった回数
    pub retry_found: u64,
    /// 深い時点の反証を余裕のある経路で流用しなかった回数
    pub tt_shallower: u64,
    /// 反復深化をまたいで持ち越した証明済み局面の数(最後の段の開始時)
    pub tt_kept: u64,
    /// 防御側の四ノビの部分木で使った節点数(全体は nodes)
    pub four_nodes: u64,
    /// AND節点の子のうち防御側の四ノビの数(展開時に数える)
    pub and_four_kids: u64,
    /// 四ノビ→止めの後の AND 節点の計測:
    /// [展開数, 親の状態あり, 親の手順が再生で通る, 四ノビと止めが親の手順の影響範囲外,
    ///  受けの合計, うち親の受けにない数, 受けが親の受けの部分集合だった節点数, (予備)]
    pub after4: [u64; 8],
    /// AND節点の展開にかかった時間(マイクロ秒): [全体, 四ノビ→止めの後]
    pub and_us: [u64; 2],
    /// 引き継ぎ: [試行, 成功]
    pub inherit: [u64; 2],
    /// OR節点の最初の VCF: [相手の四を止める局面の回数, その節点数, 通常の回数, その節点数]
    pub or_forced_vcf: [u64; 4],
    /// 石を取り除いて考える VCF 不詰の引き継ぎが効いた回数
    pub shift_hits: u64,
}

/// AND節点の脅しの状態(§5 の拡張: 四ノビの後に引き継ぐ)
#[derive(Clone)]
struct AndState {
    line: VcfLine,
    zone: crate::vcf::Zone,
    defs: Vec<u8>,
}

/// 探索の内側で参照する調査用の環境変数(起動時に1回だけ読む。毎回読むと数%遅くなる)
struct DbgEnv {
    plain4: u32,
    trace_extract: bool,
    check_fast: bool,
    debug_livelock: bool,
}

fn dbg_env() -> &'static DbgEnv {
    static E: std::sync::OnceLock<DbgEnv> = std::sync::OnceLock::new();
    E.get_or_init(|| DbgEnv {
        plain4: std::env::var("VCT_PLAIN4")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(16),
        trace_extract: std::env::var_os("VCT_TRACE_EXTRACT").is_some(),
        check_fast: std::env::var_os("VCT_CHECK_FAST").is_some(),
        debug_livelock: std::env::var_os("VCT_DEBUG_LIVELOCK").is_some(),
    })
}

/// 予算切れの読み直しで予算を何倍にするか
const RETRY_MUL: u32 = 8;

/// 手数上限の重み(四=1、それ以外の脅し=2)。相手の四を止める手も数える。
#[inline]
fn move_step(or: bool, forced: bool, kind: Option<ThreatKind>, ws: [u32; 4]) -> u32 {
    if !or || forced {
        0
    } else {
        match kind {
            Some(ThreatKind::Four) => ws[0],
            Some(ThreatKind::OpenThree) => ws[1],
            Some(ThreatKind::Mise) => ws[2],
            _ => ws[3],
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Child {
    mv: u8,
    kind: Option<ThreatKind>,
    pn0: u32,
    dn0: u32,
    /// 脅しが続くだけの四ノビ(上限まで余裕があれば後回しにする)
    idle: bool,
    /// 防御側の四ノビ
    four: bool,
}

#[derive(Clone, Debug)]
enum Reason {
    Vcf(VcfLine),
    Win(Finish),
    NoDefence,
}

struct AndPending {
    moves: Vec<usize>,
    alt: Vec<(VcfLine, crate::vcf::Zone)>,
    inherited: Option<Rc<Vec<(u8, VcfLine)>>>,
    retry_left: u32,
}

/// 分類済みの子と、OR・ANDそれぞれの未分類候補。
struct Kids {
    and_pending: Option<AndPending>,
    list: Vec<Child>,
    /// 未分類の候補(有望な順の逆: 末尾から取り出す)
    pending: Vec<u8>,
    counter_pending: bool,
}

#[derive(Clone)]
enum Eval {
    Proven(Reason),
    Disproven { independent: bool },
    Children(Rc<RefCell<Kids>>),
}

/// 未分類候補の束を表す仮想の子の証明数。分類済みの脅しがこれより弱く見えたら次の束を分類する。
const REST_PN: u32 = 16;
/// 1回に分類する候補数。脅しの分類(パス後の VCF)が VCF 節点の約半分を占めるので、少しずつ分類する。
const BATCH: usize = 4;
/// 攻め番で「相手に VCF があるか」を確かめる予算。切れたら候補を絞らないだけなので小さくてよい。
const COUNTER_THREAT_BUDGET: u32 = 30;
const DEFENCE_BATCH: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Proven,
    Disproven,
    Timeout,
    Cancelled,
}

pub struct Solver {
    att: Color,
    pub opt: SolveOptions,
    pub vcf: Vcf,
    tt: Tt,
    // 再帰フレームごとの候補参照バッファ。探索を戻ると容量を次の節点へ渡す。
    child_lookup_pool: Vec<Vec<crate::tt::ChildLookup>>,
    evals: FastMap<u64, Eval>,
    /// 脅し手の後(防御側の手番)の局面 → 分類時に見つけたパス後VCF手順
    lines: FastMap<u64, VcfLine>,
    /// AND節点の脅しの状態(VCF手順・その影響範囲・本物の受け)。四ノビ→止めの後の AND 節点で引き継ぐ
    and_state: FastMap<u64, AndState>,
    lazy_defence: bool,
    defence_retry: u32,
    threat_order_probe: bool,
    defer_counter: bool,
    /// 相手に VCF があるとき、間に合わない攻め手を分類前に除く(VCT_NO_COUNTER_FILTER で無効, 比較用)
    counter_filter: bool,
    reuse_defence_vcf: bool,
    /// AND節点の受けを退けた手順の一覧(四ノビ→止めの後の AND 節点へ引き継ぐ)。VCT_NO_ALT_INHERIT で無効
    alt_inherit: bool,
    extracted: crate::fasthash::FastMap<[u8; 225], OrProof>,
    and_alts: FastMap<u64, Rc<Vec<VcfLine>>>,
    /// 受けごとの手順(defence_witnesses)を覚えておく件数の上限(VCT_WITNESS_CAP)
    witness_cap: usize,
    pub alt_inherit_hits: u64,
    defence_witnesses: FastMap<u64, Rc<Vec<(u8, VcfLine)>>>,
    defence_witness_hits: u64,
    deferred_counters: u64,
    resolved_counters: u64,
    pub stats: Stats,
    start: Instant,
    cancel: Arc<AtomicBool>,
    aborted: Option<Outcome>,
    /// 反復深化の現在の上限と、上限に達したか
    cap: u32,
    cap_hit: bool,
    rest_pn: u32,
    /// 手数上限の重み(四, それ以外の脅し)
    w_four: u32,
    w_threat: u32,
    /// 活三・ミセ手・フクミ手(と未確定)の重み
    w_kind: [u32; 3],
    root_key: u64,
    root_history_len: usize,
    no_fast: bool,
    /// AND節点 → 兄弟の受けで勝ちにつながった攻め側の応手(キラー, §5.4.3)
    killers: FastMap<u64, u8>,
    /// 次に展開する OR 節点で最初に試す手
    hint: Option<usize>,
    cur_hint: Option<usize>,
    no_killer: bool,
    count_forced: bool,
    /// この段が最後(上限が最大値)か
    final_cap: bool,
    /// 反復深化をまたいで証明を持ち越す(VCT_NOKEEP で無効, 比較用)
    keep_proofs: bool,
    /// 予算切れを予算を増やして読み直す(VCT_NORETRY で無効, 比較用)
    retry_unknown: bool,
    /// 四ノビ前後の計測(VCT_MEASURE4 のときだけ。遅くなる)
    measure4: bool,
    /// いま展開している節点の、根からの攻め側の手数（提案を使うかどうかの判断用）
    cur_amoves: u32,
    /// 石を取り除いて考える VCF 不詰の引き継ぎ(四ノビ前後・攻め手の前後)。既定は無効、VCT_SHIFT で有効
    use_shift: bool,
    /// 内訳の切り替え(比較用): VCT_NOPAIRS(四ノビ前後)・VCT_NODVP(攻め手の前の相手 VCF)
    use_pairs: bool,
    use_dvp: bool,
    /// 探索経路上の「防御側の四ノビ F → 攻め側の止め B」の組
    pairs: Vec<(u8, u8)>,
    /// 攻め手を打つ前の局面 → 防御側の VCF があるか
    dvp: FastMap<u64, bool>,
    /// 残りの上限がこれ以下の節点では、脅しが続くだけの四ノビも先に読む(VCT_IDLENEAR)
    idle_near: u32,
    defer_all: bool,
    /// opt.hint_moves を点ごとの表にしたもの
    hint_set: [bool; CELLS],
    /// 四ノビの後の局面に、四ノビ前の受けの証明を引き継ぐ(VCT_NOINHERIT で無効)
    inherit: bool,
    inherit_tried: crate::fasthash::FastSet<u64>,
    /// 四ノビの部分木の中にいる深さ(計測用)
    in_four: u32,
    use_gain: bool,
    order_pass_vcf: bool,
    order_defence: bool,
    keep_refutations: bool,
    prune: bool,
    prune_or_k: usize,
    prune_pending: usize,
    prune_fukumi_len: usize,
    prune_leaf_vcf: u32,
    k_def: u32,
    /// history(§5.4.3 (c)): 攻め側の手 → 証明に使われた回数の重み。局面をまたいで並べ替えに使う
    history: Box<[u32; CELLS]>,
    /// counter-move: 防御側の受けの点 → それに勝った攻め側の応手
    counter: Box<[u8; CELLS]>,
    use_hist: bool,
    hist_k: u32,
    /// simulation(兄弟の受けで見つけた勝ち方の使い回し)を使うか、と1回あたりの展開上限
    use_sim: bool,
    def_w: u32,
    sim_extract: u32,
    step2_after: Duration,
    /// 最短化用の重み(すべて1)で解いているか
    unit_mode: bool,
    counter_dn: u32,
    sim_step: u32,
    sim_budget: u32,
    use_counter: bool,
    /// 分類中の OR 節点の火力(遅延計算)
    fire_before: Option<u32>,
}

const EVAL_CACHE_MAX: usize = 1 << 20;

#[inline]
fn add_sat(a: u32, b: u32) -> u32 {
    if a == INF || b == INF {
        INF
    } else {
        (a as u64 + b as u64).min(PN_MAX as u64) as u32
    }
}

impl Solver {
    pub fn new(att: Color, opt: SolveOptions, cancel: Arc<AtomicBool>) -> Self {
        let prune = opt.prune || std::env::var_os("VCT_PRUNE").is_some();
        Self::new_with_prune(att, opt, prune, cancel)
    }

    pub(crate) fn new_with_prune(
        att: Color,
        opt: SolveOptions,
        prune: bool,
        cancel: Arc<AtomicBool>,
    ) -> Self {
        let defer_all = opt.defer_all_fours || std::env::var_os("VCT_DEFERALL").is_some();
        let mut hint_set = [false; CELLS];
        for &m in opt.hint_moves.iter().flatten() {
            if m < CELLS {
                hint_set[m] = true;
            }
        }
        let unit = opt.unit_weights;
        let mut me = Solver {
            unit_mode: unit,
            att,
            tt: Tt::new(opt.tt_entries_log2),
            child_lookup_pool: Vec::new(),
            opt,
            vcf: Vcf::with_table(21),
            evals: FastMap::default(),
            lines: FastMap::default(),
            and_state: FastMap::default(),
            lazy_defence: std::env::var_os("VCT_EAGER_DEFENCE").is_none(),
            defence_retry: std::env::var("VCT_DEFENCE_RETRY")
                .ok()
                .and_then(|value| value.parse().ok())
                .unwrap_or(0),
            threat_order_probe: std::env::var_os("VCT_THREAT_ORDER_PROBE").is_some(),
            defer_counter: std::env::var_os("VCT_NO_DEFER_COUNTER").is_none(),
            counter_filter: std::env::var_os("VCT_NO_COUNTER_FILTER").is_none(),
            reuse_defence_vcf: std::env::var_os("VCT_NO_REUSE_DEFENCE_VCF").is_none(),
            extracted: Default::default(),
            alt_inherit: std::env::var_os("VCT_NO_ALT_INHERIT").is_none(),
            and_alts: FastMap::default(),
            witness_cap: std::env::var("VCT_WITNESS_CAP")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(4096),
            alt_inherit_hits: 0,
            defence_witnesses: FastMap::default(),
            defence_witness_hits: 0,
            deferred_counters: 0,
            resolved_counters: 0,
            stats: Stats::default(),
            start: Instant::now(),
            cancel,
            aborted: None,
            cap: u32::MAX,
            cap_hit: false,
            rest_pn: std::env::var("VCT_REST")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(REST_PN),
            w_four: std::env::var("VCT_W4")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(1),
            w_threat: std::env::var("VCT_WT")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(2),
            root_key: 0,
            root_history_len: 0,
            no_fast: std::env::var_os("VCT_NOFAST").is_some(),
            killers: FastMap::default(),
            hint: None,
            cur_hint: None,
            no_killer: std::env::var_os("VCT_NOKILLER").is_some(),
            count_forced: std::env::var_os("VCT_FREEFORCED").is_none(),
            final_cap: false,
            keep_proofs: std::env::var_os("VCT_NOKEEP").is_none(),
            retry_unknown: std::env::var_os("VCT_NORETRY").is_none(),
            measure4: std::env::var_os("VCT_MEASURE4").is_some(),
            cur_amoves: 0,
            // 計測では効果が出なかったので既定は無効(VCT_SHIFT で有効。v0.21 の記録を参照)
            use_shift: std::env::var_os("VCT_SHIFT").is_some(),
            use_pairs: std::env::var_os("VCT_NOPAIRS").is_none(),
            use_dvp: std::env::var_os("VCT_NODVP").is_none(),
            pairs: Vec::new(),
            dvp: FastMap::default(),
            defer_all,
            hint_set,
            idle_near: std::env::var("VCT_IDLENEAR")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(4),
            inherit: std::env::var_os("VCT_NOINHERIT").is_none(),
            inherit_tried: Default::default(),
            in_four: 0,
            use_gain: std::env::var_os("VCT_NOGAIN").is_none(),
            order_pass_vcf: std::env::var_os("VCT_PASS_VCF_ORDER").is_some(),
            order_defence: std::env::var_os("VCT_NO_DEFENCE_ORDER").is_none(),
            keep_refutations: std::env::var_os("VCT_NO_UNBOUNDED_TT").is_none(),
            prune,
            prune_or_k: std::env::var("VCT_PRUNE_K")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(0),
            prune_pending: std::env::var("VCT_PRUNE_P")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(16),
            prune_fukumi_len: std::env::var("VCT_PRUNE_FLEN")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(0),
            prune_leaf_vcf: std::env::var("VCT_PRUNE_LEAF_VCF")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(8_000),
            k_def: std::env::var("VCT_KDEF")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(0),
            history: Box::new([0; CELLS]),
            counter: Box::new([u8::MAX; CELLS]),
            use_hist: std::env::var_os("VCT_NOHIST").is_none(),
            use_sim: std::env::var_os("VCT_NOSIM").is_none(),
            def_w: std::env::var("VCT_DEFW")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(4),
            sim_extract: std::env::var("VCT_SIMX")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(400),
            step2_after: Duration::from_millis(
                std::env::var("VCT_STEP2MS")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    // 既定は常に2つずつ広げる(反証だけの中間の段を飛ばす)。証明が少し長くなることがあるが、
                    // 手数は最短化モードで縮められる。VCT_STEP2MS=ミリ秒 で「前の段がこれ以上かかったときだけ」に戻せる
                    .unwrap_or(0),
            ),
            // 四ノビの受けは後回し(初期反証数 40)。先に普通の受けを証明しておくと、
            // 四ノビ→止めの後の局面へその証明を引き継げる(try_inherit)
            counter_dn: std::env::var("VCT_CDN")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(40),
            sim_step: std::env::var("VCT_SIMB")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(300),
            sim_budget: 0,
            hist_k: std::env::var("VCT_HISTK")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(64),
            use_counter: std::env::var_os("VCT_NOCOUNTER").is_none(),
            fire_before: None,
            w_kind: match std::env::var("VCT_WK") {
                Ok(v) => {
                    let x: Vec<u32> = v.split(',').filter_map(|t| t.parse().ok()).collect();
                    [x[0], x[1], x[2]]
                }
                Err(_) => [2, 2, 2],
            },
        };
        if unit {
            me.w_four = 1;
            me.w_threat = 1;
            me.w_kind = [1, 1, 1];
        }
        me
    }

    fn forbidden(&mut self) -> &mut ForbiddenCache {
        &mut self.vcf.forbidden
    }

    #[inline]
    fn legal(&mut self, b: &Board, p: usize, c: Color) -> bool {
        c == Color::White || !self.forbidden().is_forbidden(b, p)
    }

    fn vcf(&mut self, b: &mut Board, att: Color, budget: u32) -> VcfResult {
        self.stats.vcf_calls += 1;
        let n0 = self.vcf.nodes;
        let r = self.vcf.search(b, att, budget as u64);
        self.stats.vcf_nodes += self.vcf.nodes - n0;
        r
    }

    /// 探索を実行する。盤は元に戻る。
    ///
    /// 攻め側の手数上限を 3, 4, 5, … と広げる反復深化で df-pn+ を回す(深い変化への迷い込みを防ぐ)。
    /// 上限による反証は上限ごとに無効なので df-pn の置換表は毎回作り直す。
    /// VCF の置換表と節点の展開結果は上限に依存しないので引き継ぐ。
    pub fn solve(&mut self, b: &mut Board) -> Outcome {
        self.start = Instant::now();
        if let Some(deadline) = self.start.checked_add(self.opt.time_limit) {
            self.vcf.set_limits(deadline, self.cancel.clone());
        }
        self.root_key = b.key(self.att);
        self.root_history_len = b.history().len();
        self.vcf.set_observer(self.opt.observer.clone(), self.root_history_len, self.att);
        let outcome;
        let max = self.opt.max_attacker_moves as u32;
        let max = self.opt.max_cap.unwrap_or(max * self.w_threat).max(1);
        let mut cap = match std::env::var("VCT_CAP0")
            .ok()
            .and_then(|v| v.parse::<u32>().ok())
        {
            Some(c) => c.min(max),
            None => self
                .opt
                .start_cap
                .unwrap_or(3 * self.w_threat)
                .clamp(1, max),
        };
        loop {
            self.cap = cap;
            self.cap_hit = false;
            self.final_cap = cap >= max;
            // 証明と深さに依存しない反証を次の段へ持ち越す。
            if self.keep_proofs {
                self.tt.retain_proven();
                self.stats.tt_kept = self.tt.count_proven();
            } else {
                self.tt = Tt::new(self.opt.tt_entries_log2);
            }
            let t_it = Instant::now();
            let e0 = self.stats.expansions;
            let (pn, dn) = self.mid(b, true, INF, INF, 0);
            if std::env::var_os("VCT_TRACE").is_some() {
                eprintln!(
                    "  cap={cap} {:?} exp+={} pn={pn} dn={dn}",
                    t_it.elapsed(),
                    self.stats.expansions - e0
                );
                if self.tt.child_reuse_enabled() {
                    eprintln!(
                        "  child TT: probes={} reused={} (cumulative)",
                        self.tt.child_probes, self.tt.reused
                    );
                }
                if self.defer_counter || self.reuse_defence_vcf {
                    eprintln!(
                        "  counter VCF: deferred={} resolved={} / defence witness hits={} / inherited lines={}",
                        self.deferred_counters, self.resolved_counters, self.defence_witness_hits, self.alt_inherit_hits
                    );
                }
            }
            self.stats.tt_hits += self.tt.hits;
            self.stats.tt_shallower += self.tt.shallower;
            self.stats.iterations = cap;
            if pn == 0 {
                outcome = Outcome::Proven;
                break;
            }
            if dn == 0 {
                if !self.cap_hit || cap >= max {
                    outcome = Outcome::Disproven;
                    break;
                }
                // 反証の段は全変化を読み切るので重い。前の段が重ければ上限を2つ広げて、
                // 証明の無い中間の段を飛ばす(上限が大きすぎても証明が少し長くなるだけ)
                // 最短化(重みがすべて1)では、手数の上限を1つずつ確かめる
                let step = if !self.unit_mode && t_it.elapsed() >= self.step2_after {
                    2
                } else {
                    1
                };
                cap = (cap + step).min(max);
                continue;
            }
            outcome = self.aborted.unwrap_or(Outcome::Timeout);
            break;
        }
        self.stats.elapsed = self.start.elapsed();
        self.stats.forbidden_core_calls = self.vcf.forbidden.core_calls;
        self.stats.vcf_tally = self.vcf.tally;
        self.stats.extra_hits = self.vcf.extra_hits;
        self.stats.shift_hits = self.vcf.shift_hits;
        outcome
    }

    fn check_abort(&mut self) {
        if self.aborted.is_some() {
            return;
        }
        if self.cancel.load(Ordering::Relaxed) {
            self.aborted = Some(Outcome::Cancelled);
        } else if self.start.elapsed() >= self.opt.time_limit {
            self.aborted = Some(Outcome::Timeout);
        }
    }

    fn evaluate(&mut self, b: &mut Board, or: bool, key: u64) -> Eval {
        if let Some(e) = self.evals.get(&key) {
            return e.clone();
        }
        self.stats.expansions += 1;
        // 四ノビと止めの組を除いた局面の VCF 不詰を引き継げるように(四ノビ前後の読み直しを省く)
        if self.use_shift && self.use_pairs {
            self.vcf.shift = self.pair_stones(b);
        }
        let e = if or {
            self.expand_or(b)
        } else {
            self.expand_and(b, false).0
        };
        self.vcf.shift.clear();
        // 予算切れの反証は今回の深さの TT だけに置く。展開キャッシュは次の段にも残る。
        if matches!(e, Eval::Disproven { independent: false }) {
            return e;
        }
        if self.evals.len() >= EVAL_CACHE_MAX {
            self.evals.clear();
        }
        self.evals.insert(key, e.clone());
        e
    }

    // ---- OR 節点(§5.1) ----
    fn expand_or(&mut self, b: &mut Board) -> Eval {
        let a = self.att;
        let d = a.opp();
        // 1〜3: 五・相手の四・VCF(VCF探索が五と相手の四の処理を含む)
        // 非葉 OR 節点では VCF が予算切れでも直後に四を含む全子を展開するため、
        // 予算を抑えて石の多い中終盤での VCF 爆食を防ぐ(完全性は損なわない)。
        let n0 = self.vcf.nodes;
        let or_vcf_budget = self.opt.vcf_budget.min(20_000);
        let r0 = self.vcf(b, a, or_vcf_budget);
        self.stats.site_nodes[0] += self.vcf.nodes - n0;
        if !self.measure4 {
        } else if b.has_five_point(d) {
            self.stats.or_forced_vcf[0] += 1;
            self.stats.or_forced_vcf[1] += self.vcf.nodes - n0;
        } else {
            self.stats.or_forced_vcf[2] += 1;
            self.stats.or_forced_vcf[3] += self.vcf.nodes - n0;
        }
        // 根で初手が限定されているときは、指定手から始まる五・VCF だけを証明に使う。
        // 他の手から始まる VCF があっても、下で指定手を子として読む。
        let roots = if b.key(a) == self.root_key { self.opt.root_moves.clone() } else { None };
        if let Some(r) = &roots {
            let fives = b.five_bits(a);
            if let Some(&p) = r.iter().find(|&&p| crate::vcf::zone_contains(&fives, p)) {
                return Eval::Proven(Reason::Vcf(VcfLine { moves: vec![], finish: Finish::Five(p) }));
            }
        }
        if let VcfResult::Found(l) = &r0 {
            if roots.as_ref().is_none_or(|r| first_vcf_attack(l).is_some_and(|m| r.contains(&m))) {
                return Eval::Proven(Reason::Vcf(l.clone()));
            }
        }
        let mut dfives = five_points_all(b, d);
        if dfives.len() >= 2 {
            return Eval::Disproven { independent: matches!(r0, VcfResult::NotFound) };
        }
        let zone = self.vcf.last_zone; // r0 が完全な NotFound のときだけ Some
        if let Some(zone) = zone {
            self.vcf.remember_no_four(b, a, zone);
        }
        let cands = if dfives.len() == 1 {
            // 相手の四を止めない指定手は候補にならない
            if let Some(r) = &roots {
                dfives.retain(|m| r.contains(m));
            }
            dfives
        } else {
            let mut c = match &roots {
                Some(r) => r.iter().copied().filter(|&m| b.is_empty(m)).collect(),
                None => candidates(b, a),
            };
            if let Some(z) = zone {
                // 関連領域の外に打っても VCF の探索木は変わらない → 脅しになりえない
                let before = c.len();
                c.retain(|&m| crate::vcf::zone_contains(&z, m));
                self.stats.zone_pruned += (before - c.len()) as u64;
            }
            c
        };
        let mut cands = cands;
        if self.counter_filter && roots.is_none() && !b.has_five_point(d) {
            self.drop_too_slow(b, &mut cands);
        }
        self.stats.or_exp += 1;
        self.stats.or_cands += cands.len() as u64;
        // 静的な有望度で並べる(並べ替えのみ。除外はしない, §5.4.3)
        let recent = &b.history()[self.root_history_len.min(b.history().len())..];
        let mut scored: Vec<_> = cands.into_iter().map(|m| {
            let (x, y) = xy(m);
            let distance = recent.iter().rev().take(2).map(|&p| {
                let (px, py) = xy(p as usize);
                (x - px).abs().max((y - py).abs())
            }).min().unwrap_or(0);
            (
                if self.prune {
                    static_score_pruned(b, m, a)
                } else {
                    static_score(b, m, a)
                },
                if self.use_hist { self.history[m].min(512) } else { 0 },
                std::cmp::Reverse(distance),
                std::cmp::Reverse(m),
            )
        }).collect();
        scored.sort_unstable();
        if self.stats.or_exp == 1 && std::env::var_os("VCT_TRACE_ORDER").is_some() {
            for (rank, &(score, _, _, std::cmp::Reverse(m))) in scored.iter().rev().enumerate() {
                if let Ok(coord) = renju_core::Coord::from_index(m) {
                    eprintln!("order {} {}/{} score={score}", coord.label(), rank + 1, scored.len());
                }
            }
        }
        let mut pending: Vec<u8> = scored.iter()
            .map(|&(_, _, _, std::cmp::Reverse(m))| m as u8)
            .collect();
        // 外からの提案があれば、強い候補（四・三など）と残りのそれぞれの中で、提案の順に並べ直す（末尾が先）
        if let Some(g) = self.opt.guide.clone() {
            if self.cur_amoves <= self.opt.guide_depth {
                let t = Instant::now();
                let ms: Vec<usize> = pending.iter().map(|&m| m as usize).collect();
                if let Some(sc) = g.0.attack(b.cells(), a as u8 + 1, &ms) {
                    if sc.len() == ms.len() {
                        let strong_set: Vec<bool> = scored.iter().map(|x| x.0 >= STRONG).collect();
                        let mut idx: Vec<usize> = (0..ms.len()).collect();
                        // 強い候補を後ろ（先に分類）に保ったまま、それぞれの中を提案の小さい順に
                        idx.sort_by(|&i, &j| strong_set[i].cmp(&strong_set[j]).then(sc[i].total_cmp(&sc[j])));
                        pending = idx.iter().map(|&i| ms[i] as u8).collect();
                    }
                }
                self.stats.guide_calls += 1;
                self.stats.guide_us += t.elapsed().as_micros() as u64;
            }
        }
        // 候補手順の手は先に分類する(末尾 = 最初に分類)
        if self.opt.hint_moves.is_some() {
            let (h, rest): (Vec<u8>, Vec<u8>) =
                pending.iter().partition(|&&m| self.hint_set[m as usize]);
            pending = rest;
            pending.extend(h);
        }
        let hint = self.hint.take();
        if let Some(h) = hint {
            if let Some(i) = pending.iter().position(|&m| m as usize == h) {
                let m = pending.remove(i);
                pending.push(m); // 末尾 = 最初に分類
            }
        }
        let strong = scored.iter().filter(|x| x.0 >= STRONG).count();
        if (self.opt.hint_moves.is_some() || hint.is_some())
            && strong != 0 && strong != pending.len()
        {
            let (first, rest): (Vec<_>, Vec<_>) = pending.into_iter()
                .partition(|&m| static_score(b, m as usize, a) >= STRONG || self.hint_set[m as usize]);
            pending = rest;
            pending.extend(first);
        }
        let is_root = b.key(a) == self.root_key;
        if self.prune && !is_root && self.opt.heuristic.is_none_or(|h| h.or_k == 0) {
            // 根以外の OR 節点: static_score == 0 (完全孤立点)を除外し、
            // 強い候補 + 上位 prune_pending 件の有望候補に絞る
            let keep = strong + self.prune_pending;
            let zero_end = scored.partition_point(|x| x.0 == 0);
            let drop = zero_end.max(pending.len().saturating_sub(keep));
            if drop > 0 && drop < pending.len() {
                pending.drain(..drop);
            }
        }
        let kids = Rc::new(RefCell::new(Kids {
            and_pending: None,
            list: Vec::new(),
            pending,
            counter_pending: false,
        }));
        self.cur_hint = hint;
        // 強い候補は最初に全部分類し、残りは BATCH ずつ。
        self.classify_batch(b, &kids, strong.max(BATCH));
        while kids.borrow().list.is_empty() && !kids.borrow().pending.is_empty() {
            self.classify_batch(b, &kids, BATCH);
        }
        if kids.borrow().list.is_empty() {
            return Eval::Disproven { independent: matches!(r0, VcfResult::NotFound) };
        }
        if let Some(h) = self.opt.heuristic {
            if !is_root && h.or_k > 0 {
                // 高速判定: 上位 or_k 手だけ残す(根は絞らない)
                while kids.borrow().list.len() < h.or_k && !kids.borrow().pending.is_empty() {
                    self.classify_batch(b, &kids, BATCH);
                }
                let mut k = kids.borrow_mut();
                k.list.truncate(h.or_k);
                k.pending.clear();
            }
        } else if self.prune && !is_root {
            // OR節点のみの枝刈り:
            // 1) 単発の無駄四(pn0 >= plain4)以外を優先して残す(四ノビがミセ・フクミを追い出さないように)
            // 2) 防御側(AND節点)は一切刈らないため、見つけた証明は必ず検証器を通る
            if self.prune_or_k > 0 {
                // まず有望な未分類候補(上限 prune_pending まで)を分類しきってから pn0 順で上位 prune_or_k を残す
                let rem = kids.borrow().pending.len();
                if rem > 0 {
                    self.classify_batch(b, &kids, rem);
                }
                let mut k = kids.borrow_mut();
                if k.list.len() > self.prune_or_k {
                    k.list.truncate(self.prune_or_k);
                }
            }
        }
        Eval::Children(kids)
    }

    /// 相手に VCF があるとき、四でも受けでもない候補を分類の前に除く。
    /// 相手の手順の影響範囲の外に打っても手順はそのまま通るので、その手は次の AND 節点で
    /// 「攻めが遅い」と反証される。先に除いても証明・反証の結論は変わらない。
    fn drop_too_slow(&mut self, b: &mut Board, cands: &mut Vec<usize>) {
        let a = self.att;
        let d = a.opp();
        let n0 = self.vcf.nodes;
        let r = self.vcf(b, d, COUNTER_THREAT_BUDGET);
        self.stats.site_nodes[2] += self.vcf.nodes - n0;
        let VcfResult::Found(line) = r else {
            return;
        };
        let zone = line_influence_mut(b, d, &line);
        let fours = b.four_bits(a);
        let before = cands.len();
        cands.retain(|&m| {
            crate::vcf::zone_contains(&zone, m) || crate::vcf::zone_contains(&fours, m)
        });
        self.stats.counter_pruned += (before - cands.len()) as u64;
    }

    /// 未分類の候補を n 個分類して、脅しを子に加える。
    fn classify_batch(&mut self, b: &mut Board, kids: &Rc<RefCell<Kids>>, n: usize) {
        self.fire_before = None;
        let a = self.att;
        let d = a.opp();
        let tb = self.opt.threat_vcf_budget as u64;
        for _ in 0..n {
            let Some(m) = kids.borrow_mut().pending.pop() else {
                break;
            };
            let m = m as usize;
            self.stats.vcf_calls += 1;
            let n0 = self.vcf.nodes;
            // 禁手判定(renju-core)は重いので、脅しと分かった手だけ確かめる
            let score_fire = self.use_gain && self.cur_hint != Some(m) && !self.hint_set[m];
            let mut after = None;
            let cl = classify_with(b, a, m, &mut self.vcf, tb, None, |b, line| {
                if score_fire {
                    if !self.order_pass_vcf {
                        after = Some(fire_after_play(b, a, m));
                        return;
                    }
                    let block = first_vcf_attack(line).filter(|&p| {
                        b.is_empty(p) && (d != Color::Black
                            || !crate::forbidden::may_be_forbidden(b, p)
                            || crate::forbidden::core_forbidden(b, p).is_none())
                    });
                    after = Some(if let Some(p) = block {
                        b.play(p, d);
                        let fire = firepower(b, a);
                        b.undo();
                        fire
                    } else {
                        firepower(b, a)
                    });
                }
            });
            self.stats.site_nodes[1] += self.vcf.nodes - n0;
            if !matches!(cl, Classified::NotThreat) && !self.legal(b, m, a) {
                continue;
            }
            let child = match cl {
                Classified::Threat(k, line) => {
                    if self.prune
                        && self.prune_fukumi_len > 0
                        && b.key(a) != self.root_key
                        && k == ThreatKind::Fukumi
                        && line
                            .as_ref()
                            .is_some_and(|l| l.attacker_moves() >= self.prune_fukumi_len)
                    {
                        continue;
                    }
                    let length_penalty = if self.order_pass_vcf {
                        line.as_ref().map_or(0, |l| l.attacker_moves().saturating_sub(2).min(6) as u32)
                    } else {
                        0
                    };
                    let order_bonus = if self.threat_order_probe
                        && self.cur_hint != Some(m) && !self.hint_set[m]
                    {
                        self.threat_order_bonus(b, m, k, line.as_ref())
                    } else {
                        0
                    };
                    if let Some(l) = line {
                        if self.lines.len() >= EVAL_CACHE_MAX {
                            self.lines.clear();
                        }
                        self.lines.insert(b.key_after(m, a, d), l);
                    }
                    let hs = if self.use_hist {
                        self.history[m].min(512)
                    } else {
                        0
                    };
                    let pn0 = if self.cur_hint == Some(m) || self.hint_set[m] {
                        1
                    } else if self.use_gain {
                        // 打った後(四なら止められた後)の火力の伸びで、形だけの初期値を補正する(§5.4)
                        let before = *self.fire_before.get_or_insert_with(|| firepower(b, a));
                        let after = after.unwrap_or_else(|| fire_after(b, a, m));
                        let gain = after.saturating_sub(before);
                        let base = initial_pn(k, b, m, a);
                        ((base * 60) / (60 + gain)).max(1)
                    } else {
                        initial_pn(k, b, m, a)
                    };
                    let pn0 = if self.cur_hint == Some(m) || self.hint_set[m] {
                        1
                    } else {
                        let ranked = ((pn0 + length_penalty) * self.hist_k) / (self.hist_k + hs);
                        if order_bonus == 0 {
                            ranked.max(1)
                        } else {
                            (ranked.saturating_mul(8) / (8 + order_bonus)).max(1)
                        }
                    };
                    Child {
                        mv: m as u8,
                        kind: Some(k),
                        pn0,
                        dn0: 1,
                        idle: false,
                        four: false,
                    }
                }
                Classified::Unknown => Child {
                    mv: m as u8,
                    kind: None,
                    pn0: 20,
                    dn0: 1,
                    idle: false,
                    four: false,
                },
                Classified::NotThreat => continue,
            };
            self.stats.or_kids += 1;
            let mut k = kids.borrow_mut();
            let pos = k.list.partition_point(|c| c.pn0 <= child.pn0);
            k.list.insert(pos, child);
        }
    }

    // ---- AND 節点(§5.1, §5.3) ----
    /// `early` = 子がすべて手数上限の葉: 生き残る受けが1つ見つかった時点で反証を返す。
    /// 戻り値の bool は「上限に依存しない完全な結果か」(false なら展開キャッシュに入れない)。
    /// A bounded look at the continuation. This changes proof-number seeds only.
    fn threat_order_bonus(
        &mut self, b: &mut Board, mv: usize, kind: ThreatKind, line: Option<&VcfLine>,
    ) -> u32 {
        let a = self.att;
        let d = a.opp();
        let geometry = geom();
        let connected = b.history().iter().rev()
            .find(|&&p| b.get(p as usize) == crate::board::cell_of(a))
            .is_some_and(|&p| crate::vcf::zone_contains(&geometry.near2[p as usize], mv));
        let mut bonus = if connected { 2 } else { 0 };
        b.play(mv, a);
        if let Some(line) = line {
            let zone = line_influence_mut(b, a, line);
            let fours = b.four_bits(d);
            let mut ordinary = crate::board::bits_iter(std::array::from_fn(|i| zone[i] & !fours[i]))
                .filter(|&p| b.is_empty(p))
                .collect::<Vec<_>>();
            if ordinary.len() <= 12 {
                ordinary.retain(|&p| {
                    b.play(p, d);
                    let holds = self.vcf.follow_line(b, a, line);
                    b.undo();
                    !holds
                });
                bonus += match ordinary.len() {
                    0 => 16,
                    1 => 8,
                    2 => 4,
                    _ => 0,
                };
            }
        } else if kind == ThreatKind::Four {
            let stops = five_points_all(b, a);
            if let [stop] = stops.as_slice() {
                b.play(*stop, d);
                let followup = crate::board::bits_iter(geometry.near4[mv])
                    .any(|p| b.is_empty(p) && static_score(b, p, a) >= STRONG);
                b.undo();
                if followup {
                    bonus += 4;
                }
            }
        }
        b.undo();
        bonus
    }

    fn expand_and(&mut self, b: &mut Board, early: bool) -> (Eval, bool) {
        let a = self.att;
        let d = a.opp();
        if !five_points_all(b, d).is_empty() {
            return (Eval::Disproven { independent: true }, true); // 防御側が五を打つ
        }
        let afives = five_points_all(b, a);
        if afives.len() >= 2 {
            return (Eval::Proven(Reason::Win(Finish::DoubleFour(afives))), true);
        }
        if let Some(&s) = afives.first() {
            if d == Color::Black && self.forbidden().is_forbidden(b, s) {
                return (Eval::Proven(Reason::Win(Finish::ForbiddenStop(s))), true);
            }
            return (
                Eval::Children(Rc::new(RefCell::new(Kids {
                    and_pending: None,
                    list: vec![Child {
                        mv: s as u8,
                        kind: None,
                        pn0: 1,
                        dn0: 1,
                        idle: false,
                        four: false,
                    }],
                    pending: vec![],
                    counter_pending: false,
                }))),
                true,
            );
        }
        // 直前の攻め手は四以外の脅し
        let t_and = Instant::now();
        let after4 = if self.measure4 || self.reuse_defence_vcf || self.alt_inherit {
            self.after_four(b)
        } else {
            None
        };
        // 予算切れの逆VCF判定は、すべての受けに勝てそうになった時点で再開する。
        let budget = if self.defer_counter {
            self.opt.vcf_budget.min(128)
        } else {
            self.opt.vcf_budget
        };
        let counter = self.defender_vcf(b, budget);
        if counter.is_found() {
            return (Eval::Disproven { independent: true }, true); // 攻めが遅い
        }
        let counter_pending = self.defer_counter && matches!(counter, VcfResult::Unknown);
        self.deferred_counters += u64::from(counter_pending);
        let inherited_line = if self.alt_inherit {
            after4.and_then(|key| {
                let lines = self.and_alts.get(&key)?;
                lines.first().cloned()
            })
        } else {
            None
        };
        let line = match self.lines.get(&b.key(d)).cloned().or_else(|| {
            let line = inherited_line?;
            let actual = self.vcf.follow_line_trace(b, a, &line)?;
            self.alt_inherit_hits += 1;
            Some(actual)
        }) {
            Some(l) => l,
            None => match self.vcf(b, a, self.opt.vcf_budget) {
                VcfResult::Found(l) => l,
                VcfResult::NotFound => return (Eval::Disproven { independent: true }, true), // 脅しでなかった
                VcfResult::Unknown if !self.retry_unknown => return (Eval::Disproven { independent: false }, true),
                VcfResult::Unknown => {
                    // 予算切れを「脅しでない」と決めつけず、予算を増やして読み直す
                    match self.vcf(b, a, self.opt.vcf_budget.saturating_mul(RETRY_MUL)) {
                        VcfResult::Found(l) => {
                            self.stats.retry_found += 1;
                            l
                        }
                        VcfResult::NotFound => return (Eval::Disproven { independent: true }, true),
                        VcfResult::Unknown => {
                            // それでも判定不能: 反証として扱うが、不確実として数える
                            self.stats.unsure += 1;
                            return (Eval::Disproven { independent: false }, true);
                        }
                    }
                }
            },
        };
        // 禁手の依存範囲は受けの超集合と影響範囲で共有する(盤を複製せずに b の上で求める)
        let closure = forbidden_closure_mut(b, a, &line);
        let sup = defence_superset_with(b, a, &line, &closure);
        let mut alt: Vec<(VcfLine, crate::vcf::Zone)> =
            vec![(line.clone(), line_influence_with(b, a, &line, &closure))];
        // 四ノビ→止めの後なら、四ノビ前の AND 節点で受けを退けた手順を、この局面で通るものだけ加える。
        // 影響範囲はこの局面で計算し直すので、近道(範囲外の受けは再生せずに退けたとみなす)にも使える
        if self.alt_inherit {
            if let Some(ps) = after4.and_then(|k| self.and_alts.get(&k).cloned()) {
                for l in ps.iter() {
                    if alt.len() >= 6 {
                        break;
                    }
                    if alt.iter().any(|(x, _)| x == l) {
                        continue;
                    }
                    // 途中で五が打てると手順の途中で通ることがある。実際に通った手順(この局面で
                    // 打てる手だけ)を使う(元の手順には、四ノビ・止めで埋まった点が含まれうる)
                    if let Some(t) = self.vcf.follow_line_trace(b, a, l) {
                        if alt.iter().any(|(x, _)| *x == t) {
                            continue;
                        }
                        let z = line_influence_mut(b, a, &t);
                        alt.push((t, z));
                        self.alt_inherit_hits += 1;
                    }
                }
            }
        }
        self.stats.and_exp += 1;
        self.stats.and_cands += sup.len() as u64;
        let inherited = if self.reuse_defence_vcf {
            after4.and_then(|key| self.defence_witnesses.get(&key).cloned())
        } else {
            None
        };
        let lazy = self.lazy_defence && !early && !self.measure4
            && self.opt.heuristic.is_none() && self.opt.guide.is_none();
        let mut moves = sup;
        if !self.no_fast && !dbg_env().check_fast {
            let mut keep = [u64::MAX; 4];
            for (_, zone) in &alt {
                for (mask, word) in keep.iter_mut().zip(zone) {
                    *mask &= word;
                }
            }
            let fours = b.four_bits(d);
            for (mask, word) in keep.iter_mut().zip(fours) {
                *mask |= word;
            }
            let before = moves.len();
            moves.retain(|&m| crate::vcf::zone_contains(&keep, m));
            self.stats.line_fast += (before - moves.len()) as u64;
            self.stats.defence_prefiltered += (before - moves.len()) as u64;
        }
        if lazy {
            if let Some(Eval::Children(parent)) = after4.and_then(|key| self.evals.get(&key)) {
                let parent = parent.borrow();
                moves.sort_by_key(|&m| !parent.list.iter().any(|c| c.mv as usize == m));
            }
        }
        let count = if lazy { DEFENCE_BATCH } else { moves.len() };
        let mut pending = AndPending {
            moves,
            alt,
            inherited,
            retry_left: self.defence_retry.saturating_mul(4),
        };
        let (mut kids, stopped) = self.classify_defences(b, &mut pending, count, early);
        if stopped {
            return (Eval::Disproven { independent: false }, false);
        }
        let alt = &pending.alt;
        self.stats.and_kids += kids.len() as u64;
        if self.measure4 {
            let us = t_and.elapsed().as_micros() as u64;
            self.stats.and_us[0] += us;
            if let Some(pk) = after4 {
                self.stats.and_us[1] += us;
                let m = &mut self.stats.after4;
                m[0] += 1;
                if let Some(ps) = self.and_state.get(&pk).cloned() {
                    self.stats.after4[1] += 1;
                    let h = b.history();
                    let (f, bb) = (h[h.len() - 2] as usize, h[h.len() - 1] as usize);
                    if self.vcf.follow_line(b, a, &ps.line) {
                        self.stats.after4[2] += 1;
                    }
                    if !crate::vcf::zone_contains(&ps.zone, f)
                        && !crate::vcf::zone_contains(&ps.zone, bb)
                    {
                        self.stats.after4[3] += 1;
                    }
                    let extra = kids.iter().filter(|c| !ps.defs.contains(&c.mv)).count() as u64;
                    self.stats.after4[4] += kids.len() as u64;
                    self.stats.after4[5] += extra;
                    if extra == 0 {
                        self.stats.after4[6] += 1;
                    }
                }
            }
            if self.and_state.len() >= EVAL_CACHE_MAX {
                self.and_state.clear();
            }
            self.and_state.insert(
                b.key(d),
                AndState {
                    line: line.clone(),
                    zone: alt[0].1,
                    defs: kids.iter().map(|c| c.mv).collect(),
                },
            );
        }
        let and_pending = (!pending.moves.is_empty()).then_some(pending);
        if kids.is_empty() && and_pending.is_none() && !counter_pending {
            return (Eval::Proven(Reason::NoDefence), true);
        }
        kids.sort_by_key(|c| c.dn0);
        // 外からの提案: 初期の反証数が同じ受けの中で、反証しやすいと見た受けを先にする（同点の並べ替えだけ）
        if let Some(g) = self.opt.guide.clone() {
            if self.cur_amoves <= self.opt.guide_depth && kids.len() > 1 {
                let t = Instant::now();
                let ms: Vec<usize> = kids.iter().map(|c| c.mv as usize).collect();
                if let Some(sc) = g.0.defence(b.cells(), self.att as u8 + 1, &ms) {
                    if sc.len() == ms.len() {
                        let mut v: Vec<(Child, f32)> = kids.iter().copied().zip(sc).collect();
                        v.sort_by(|x, y| x.0.dn0.cmp(&y.0.dn0).then(y.1.total_cmp(&x.1)));
                        kids = v.into_iter().map(|x| x.0).collect();
                    }
                }
                self.stats.guide_calls += 1;
                self.stats.guide_us += t.elapsed().as_micros() as u64;
            }
        }
        if let Some(h) = self.opt.heuristic {
            // 高速判定: 四ノビは and_four_k 手、それ以外は and_k 手だけ読む
            let (mut fours, mut others): (Vec<Child>, Vec<Child>) = kids
                .into_iter()
                .partition(|c| flags4(b, c.mv as usize, d).iter().any(|&f| f & FOUR != 0));
            fours.truncate(h.and_four_k);
            others.truncate(h.and_k);
            kids = others;
            kids.extend(fours);
            kids.sort_by_key(|c| c.dn0);
        }
        (
            Eval::Children(Rc::new(RefCell::new(Kids {
                and_pending,
                list: kids,
                pending: vec![],
                counter_pending,
            }))),
            true,
        )
    }

    fn classify_defences(
        &mut self,
        b: &mut Board,
        pending: &mut AndPending,
        count: usize,
        early: bool,
    ) -> (Vec<Child>, bool) {
        let a = self.att;
        let d = a.opp();
        let fours = b.four_bits(d);
        let alt = &mut pending.alt;
        let line = alt[0].0.clone();
        let inherited = &pending.inherited;
        let mut kids = Vec::new();
        let count = count.min(pending.moves.len());
        let mut witnesses = Vec::new();
        for dd in pending.moves.drain(..count) {
            let counter4 = crate::vcf::zone_contains(&fours, dd)
                || flags4(b, dd, d).iter().any(|&f| f & FOUR != 0);
            let outside = !counter4 && !self.no_fast
                && alt.iter().any(|(_, zone)| !crate::vcf::zone_contains(zone, dd));
            if outside && !dbg_env().check_fast {
                self.stats.line_fast += 1;
                self.stats.defence_prefiltered += 1;
                continue;
            }
            self.stats.defence_classified += 1;
            if !self.legal(b, dd, d) {
                continue;
            }
            let flags4_before = flags4(b, dd, d);
            b.play(dd, d);
            // 四ノビ dd とその止め点が、元の手順の影響範囲の外にあるか(脅しが続く=無駄な四ノビ)
            let idle_four = flags4_before.iter().any(|&f| f & FOUR != 0) && {
                let mut st = crate::board::bits_iter(b.five_bits(d));
                match (st.next(), st.next()) {
                    (Some(stop), None) => {
                        !crate::vcf::zone_contains(&alt[0].1, dd)
                            && !crate::vcf::zone_contains(&alt[0].1, stop)
                    }
                    _ => false,
                }
            };
            // まず既知の手順(元の手順と、他の受けで見つかった別手順)が通るかを再生だけで確かめ、
            // だめなら探索する
            let n0 = self.vcf.nodes;
            // 受けが防御側の四なら必ず再生で確かめる(攻め側は止めないといけない)
            let mut refuted = alt.iter().any(|(l, _)| self.vcf.follow_line(b, a, l));
            assert!(!outside || refuted, "defence {dd} outside the influence zone broke a VCF line");
            if !refuted {
                if let Some(line) = inherited.as_ref().and_then(|lines| {
                    let i = lines.binary_search_by_key(&(dd as u8), |(mv, _)| *mv).ok()?;
                    Some(&lines[i].1)
                }) {
                    // 四ノビと止めで合法性や応手が変わるので、実盤面で再生した結果だけを使う。
                    if self.vcf.follow_line(b, a, line) {
                        self.defence_witness_hits += 1;
                        witnesses.push((dd as u8, line.clone()));
                        refuted = true;
                    }
                }
            }
            let mut unsure = false;
            if !refuted {
                let mut r2 = self.vcf(b, a, self.opt.defence_vcf_budget);
                // Spend extra work on ordinary replies still unresolved after a cheap VCF search.
                // Keep the budget across batches of this AND node.
                if !early && !counter4 && matches!(r2, VcfResult::Unknown) {
                    let mut tried = self.opt.defence_vcf_budget;
                    for factor in [4, 16, 64, 256] {
                        let budget = self.opt.defence_vcf_budget.max(1).saturating_mul(factor)
                            .min(self.defence_retry)
                            .min(pending.retry_left);
                        if budget <= tried || self.aborted.is_some() {
                            break;
                        }
                        tried = budget;
                        let before = self.vcf.nodes;
                        r2 = self.vcf(b, a, budget);
                        let spent = (self.vcf.nodes - before).min(u64::from(u32::MAX)) as u32;
                        pending.retry_left = pending.retry_left.saturating_sub(spent);
                        if !matches!(r2, VcfResult::Unknown) || budget >= self.defence_retry {
                            break;
                        }
                    }
                }
                unsure = matches!(r2, VcfResult::Unknown);
                if let VcfResult::Found(l2) = r2 {
                    refuted = true;
                    if self.reuse_defence_vcf {
                        witnesses.push((dd as u8, l2.clone()));
                    }
                    if alt.len() < 4 {
                        // l2 はこの受け dd がある局面で見つかった手順。dd に依存しうる(例: 白石が黒の
                        // 三三を解いて着手を合法にする)ので、dd のない局面でも通る場合だけ近道に使う
                        b.undo();
                        let ok_here = self.vcf.follow_line(b, a, &l2);
                        let z = if ok_here {
                            line_influence_mut(b, a, &l2)
                        } else {
                            [u64::MAX; 4] // 近道には使わない(再生だけ)
                        };
                        b.play(dd, d);
                        alt.push((l2, z));
                    }
                }
            }
            self.stats.site_nodes[4] += self.vcf.nodes - n0;
            // 受けた後に攻め側に残る火力(§5.4.1)。小さいほど良い受けなので先に試す(§5.4.3)
            let fire = if refuted || early { 0 } else { firepower(b, a) };
            b.undo();
            if refuted {
                continue; // その受けは攻め側のVCFで負ける
            }
            if early {
                return (kids, true); // 生き残る受けがある(上限の葉なので攻め側は続けられない)
            }
            let counter = counter4;
            if counter {
                self.stats.and_four_kids += 1;
            }
            kids.push(Child {
                idle: counter && idle_four,
                four: counter,
                mv: dd as u8,
                kind: None,
                // 受けた後に攻め側の火力が小さいほど勝ち切りにくい(§5.4.3: |D|×(1+K/(1+S)))
                // 予算切れで判定できなかった受けは、実は攻め側のVCFで負けることが多い。
                // 読み切った本物の受けより軽く数えて、AND節点の証明数を水増ししない
                pn0: if unsure {
                    1
                } else if self.k_def == 0 {
                    self.def_w
                } else {
                    self.def_w + self.k_def / (1 + fire / 4)
                },
                dn0: if unsure {
                    30
                } else if counter {
                    1
                } else if self.order_defence {
                    defence_dn(b, a, dd, flags4_before, &line, fire)
                } else {
                    (1 + fire / 8).min(30)
                },
            });
        }
        let key = b.key(d);
        if self.alt_inherit {
            if self.and_alts.len() >= EVAL_CACHE_MAX {
                self.and_alts.clear();
            }
            self.and_alts
                .insert(key, Rc::new(alt.iter().map(|(l, _)| l.clone()).collect()));
        }
        if !witnesses.is_empty() {
            if self.defence_witnesses.len() >= self.witness_cap {
                self.defence_witnesses.clear();
            }
            let stored = Rc::make_mut(self.defence_witnesses.entry(key).or_default());
            stored.extend(witnesses);
            stored.sort_unstable_by_key(|(mv, _)| *mv);
        }
        (kids, false)
    }

    fn classify_and_batch(&mut self, b: &mut Board, kids: &RefCell<Kids>, count: usize) {
        let mut kids = kids.borrow_mut();
        if let Some(mut pending) = kids.and_pending.take() {
            let (mut batch, _) = self.classify_defences(b, &mut pending, count, false);
            self.stats.and_kids += batch.len() as u64;
            batch.sort_by_key(|c| c.dn0);
            kids.list.extend(batch);
            if !pending.moves.is_empty() {
                kids.and_pending = Some(pending);
            }
        }
    }

    /// 経路上の「四ノビ F → 止め B」の組のうち、盤上にそのままあるものの石(VCF の shift 用)。
    fn pair_stones(&self, b: &Board) -> Vec<(usize, Color)> {
        let a = self.att;
        let d = a.opp();
        let mut v = Vec::new();
        for &(f, bb) in &self.pairs {
            let (f, bb) = (f as usize, bb as usize);
            if b.get(f) == crate::board::cell_of(d) && b.get(bb) == crate::board::cell_of(a) {
                v.push((f, d));
                v.push((bb, a));
            }
        }
        v
    }

    /// AND 節点(攻め側が四以外の脅し m を打った直後)で、防御側の VCF を探す。
    /// m を打つ前の局面 P の防御側の VCF を一度だけ読み(結果は OR 節点ごとに覚える)、
    /// P で不詰なら、m を取り除いて考えてよい石として VCF 探索器に渡す。
    /// m が P の不詰の関連領域の外なら、探索せずに不詰と分かる(tests/zone_transfer.rs)。
    fn defender_vcf(&mut self, b: &mut Board, budget: u32) -> VcfResult {
        let a = self.att;
        let d = a.opp();
        let n0 = self.vcf.nodes;
        let m = b.history().last().map(|&m| m as usize);
        let r = match m {
            Some(m) if self.use_shift && self.use_dvp && b.get(m) == crate::board::cell_of(a) => {
                let pk = b.key(d) ^ Board::zobrist_stone(a, m);
                let p_found = match self.dvp.get(&pk) {
                    Some(&f) => f,
                    None => {
                        b.undo();
                        let f = self.vcf(b, d, budget).is_found();
                        b.play(m, a);
                        if self.dvp.len() >= EVAL_CACHE_MAX {
                            self.dvp.clear();
                        }
                        self.dvp.insert(pk, f);
                        f
                    }
                };
                if p_found {
                    self.vcf(b, d, budget)
                } else {
                    self.vcf.shift.push((m, a));
                    let r = self.vcf(b, d, budget);
                    self.vcf.shift.pop();
                    r
                }
            }
            _ => self.vcf(b, d, budget),
        };
        self.stats.site_nodes[2] += self.vcf.nodes - n0;
        r
    }

    /// AND の勝ちを確定する前に、保留していた逆VCFを調べる。
    /// None は未確定のまま期限切れ・中止。反証として置換表に入れない。
    fn finish_counter_check(&mut self, b: &mut Board, key: u64, kids: &RefCell<Kids>) -> Option<bool> {
        if !kids.borrow().counter_pending {
            return Some(true);
        }
        let mut budget = self.opt.vcf_budget.clamp(128, 4096);
        loop {
            self.check_abort();
            if self.aborted.is_some() {
                return None;
            }
            match self.defender_vcf(b, budget) {
                VcfResult::Found(_) => {
                    self.resolved_counters += 1;
                    self.evals.insert(key, Eval::Disproven { independent: true });
                    return Some(false);
                }
                VcfResult::NotFound => {
                    self.resolved_counters += 1;
                    kids.borrow_mut().counter_pending = false;
                    return Some(true);
                }
                VcfResult::Unknown => {
                    let next = budget.saturating_mul(2);
                    if next == budget {
                        self.aborted = Some(Outcome::Timeout);
                        return None;
                    }
                    budget = next;
                }
            }
        }
    }

    /// 四ノビ→止めの後の AND 節点 X'(= X + F + B)で受け mv を読む前に、
    /// 四ノビ前の AND 節点 X で同じ受け mv が証明済みなら、その証明を X' + mv で再現してみる。
    /// 成功すれば X' + mv を証明済みとして置換表に記録して true。
    fn try_inherit(&mut self, b: &mut Board, mv: usize) -> bool {
        let a = self.att;
        let d = a.opp();
        let h = b.history();
        if h.len() < 2 {
            return false;
        }
        let (f, bb) = (h[h.len() - 2] as usize, h[h.len() - 1] as usize);
        if b.get(f) != crate::board::cell_of(d) || b.get(bb) != crate::board::cell_of(a) {
            return false;
        }
        // 四ノビ前の局面 + mv が証明済みでなければ継承できない(盤を戻す前に確かめる。ほとんどがここで終わる)
        if !self.tt.is_proven_key(
            b.key_after(mv, d, a) ^ Board::zobrist_stone(d, f) ^ Board::zobrist_stone(a, bb),
        ) {
            return false;
        }
        b.undo();
        let is_four = crate::board::bits_iter(b.five_bits(d)).any(|p| p == bb);
        b.undo();
        let mut proof = None;
        if is_four && self.legal(b, mv, d) {
            let pkey = b.key_after(mv, d, a);
            if self.tt.get(pkey).is_some_and(|v| v.0 == 0) {
                let ikey = pkey ^ Board::zobrist_stone(d, f) ^ Board::zobrist_stone(a, bb);
                if self.inherit_tried.insert(ikey) {
                    b.play(mv, d);
                    let mut eb = self.sim_extract;
                    proof = self.light_extract_or(b, &mut eb);
                    b.undo();
                }
            }
        }
        b.play(f, d);
        b.play(bb, a);
        let Some(proof) = proof else {
            return false;
        };
        self.stats.inherit[0] += 1;
        self.sim_budget = self.sim_step;
        b.play(mv, d);
        let ok = self.simulate_or(b, &proof);
        b.undo();
        if ok {
            self.stats.inherit[1] += 1;
        }
        ok
    }

    /// 直前の2手が「防御側の四ノビ F → 攻め側の止め B」なら、F を打つ前の AND 節点のキーを返す。
    fn after_four(&mut self, b: &mut Board) -> Option<u64> {
        let a = self.att;
        let d = a.opp();
        let h = b.history();
        if h.len() < 2 {
            return None;
        }
        let (f, bb) = (h[h.len() - 2] as usize, h[h.len() - 1] as usize);
        if b.get(f) != crate::board::cell_of(d) || b.get(bb) != crate::board::cell_of(a) {
            return None;
        }
        let pk = b.key(d) ^ Board::zobrist_stone(d, f) ^ Board::zobrist_stone(a, bb);
        if !self.measure4 && !self.defence_witnesses.contains_key(&pk)
            && !self.and_alts.contains_key(&pk) && !self.evals.contains_key(&pk)
        {
            return None;
        }
        // B が F の四を止めた手か(B を除いた盤で B が防御側の五の点か)。盤は動かさずに調べる
        b.five_if_vacant(bb, d).then_some(pk)
    }

    // ---- df-pn+ 本体(§5.4.5) ----
    fn mid(&mut self, b: &mut Board, or: bool, th_pn: u32, th_dn: u32, amoves: u32) -> (u32, u32) {
        self.stats.nodes += 1;
        if self.stats.nodes & 63 == 0 {
            self.check_abort();
        }
        let side = if or { self.att } else { self.att.opp() };
        let key = b.key(side);
        if let Some((pn, dn)) = self.tt.get_at(key, amoves) {
            if pn == 0 || dn == 0 || pn >= th_pn || dn >= th_dn || self.aborted.is_some() {
                return (pn, dn);
            }
        }
        if self.aborted.is_some() {
            return (1, 1);
        }
        if self.opt.observer.is_some() && self.stats.nodes & 63 == 0 {
            self.vcf.observe(b);
        }
        if or && amoves >= self.cap && !self.evals.contains_key(&key) {
            // 手数上限の葉: 脅しの分類はせず、VCF の有無だけを見る
            self.cap_hit = true;
            let n0 = self.vcf.nodes;
            let leaf_budget = if !self.final_cap {
                self.opt.vcf_budget.min(self.prune_leaf_vcf)
            } else {
                self.opt.vcf_budget
            };
            let mut r = self.vcf(b, self.att, leaf_budget);
            if matches!(r, VcfResult::Unknown) && self.final_cap && self.retry_unknown {
                // 最後の段では、予算切れを反証にする前に予算を増やして読み直す
                // (それより前の段なら、次の段でこの局面は普通に展開される)
                r = self.vcf(b, self.att, self.opt.vcf_budget.saturating_mul(RETRY_MUL));
                if matches!(r, VcfResult::Unknown) {
                    self.stats.unsure += 1;
                }
            }
            self.stats.site_nodes[0] += self.vcf.nodes - n0;
            return if r.is_found() {
                self.tt.store(key, 0, INF, 1);
                (0, INF)
            } else {
                // 手数上限による反証: この手数以上の経路でだけ流用する
                self.tt.store_at(key, INF, 0, 1, amoves);
                (INF, 0)
            };
        }
        self.cur_amoves = amoves;
        let can_keep_refutation = self.keep_refutations
            && self.opt.heuristic.is_none()
            && self.opt.root_moves.is_none();
        let kids = match self.evaluate(b, or, key) {
            Eval::Proven(_) => {
                self.tt.store(key, 0, INF, 1);
                return (0, INF);
            }
            Eval::Disproven { independent } => {
                if independent && can_keep_refutation {
                    self.tt.store_unbounded_refutation(key, 1);
                } else {
                    self.tt.store_at(key, INF, 0, 1, amoves);
                }
                return (INF, 0);
            }
            Eval::Children(k) => k,
        };
        if or && amoves >= self.cap {
            // 手数上限。置換表に入れないと親が同じ子を呼び続けるので、この反復内の反証として記録する
            self.cap_hit = true;
            self.tt.store_at(key, INF, 0, 1, amoves);
            return (INF, 0);
        }
        self.stats.max_depth = self.stats.max_depth.max(amoves);
        let n0 = self.stats.nodes;
        let child_side = side.opp();
        let forced = or && !self.count_forced && b.has_five_point(side.opp());
        // 防御側の四を止める OR 節点か(四ノビ F → 止め B の組を経路に積む)
        let blocking = or && b.has_five_point(side.opp());
        let ws = [self.w_four, self.w_kind[0], self.w_kind[1], self.w_kind[2]];
        let reuse_children = self.tt.child_reuse_enabled();
        let mut previous = self.child_lookup_pool.pop().unwrap_or_default();
        loop {
            let trace_selection = dbg_env().debug_livelock
                && self.stats.nodes > 2_000_000
                && self.stats.nodes < 2_000_040;
            let mut trace_values = Vec::new();
            let mut sum = 0;
            let mut best = 0;
            let mut best_value = (INF, INF);
            let mut smallest = INF;
            let mut second = INF;
            // 子の置換表を引く同じ走査で、和および最良・次点を求める。
            let mut select = |i, (pn, dn)| {
                let (value, addend) = if or { (pn, dn) } else { (dn, pn) };
                sum = add_sat(sum, addend);
                if i == 0 || value < smallest {
                    second = smallest;
                    smallest = value;
                    best = i;
                    best_value = (pn, dn);
                } else {
                    second = second.min(value);
                }
                if trace_selection {
                    trace_values.push((pn, dn));
                }
            };
            let (rest_idx, rest) = {
                let k = kids.borrow();
                // 少数の候補では、キャッシュの初期化より置換表を直接引く方が安い。
                if reuse_children && k.list.len() >= 8 {
                    previous.resize(k.list.len(), crate::tt::ChildLookup::default());
                }
                for (i, c) in k.list.iter().enumerate() {
                    let ck = b.key_after(c.mv as usize, side, child_side);
                    let cam = amoves + move_step(or, forced, c.kind, ws);
                    // 脅しが続くだけの四ノビは、上限まで余裕があるとき後回しにする
                    // (先に普通の受けを証明すると、四ノビの後の局面へ引き継げる)。
                    // 上限の近くでは、四ノビ→止めで手数が尽きて反証が早く済むので先に読む
                    let dn0 = if (c.four && self.defer_all)
                        || (c.idle && self.cap.saturating_sub(amoves) > self.idle_near)
                    {
                        self.counter_dn
                    } else {
                        c.dn0
                    };
                    let value = if let Some(cached) = previous.get_mut(i) {
                        self.tt.get_child(cached, ck, cam)
                    } else {
                        self.tt.child_probes += u64::from(reuse_children);
                        self.tt.get_at(ck, cam)
                    };
                    select(i, value.unwrap_or((c.pn0, dn0)));
                }
                (k.list.len(), !k.pending.is_empty() || k.and_pending.is_some())
            };
            // 未分類候補の束(仮想の子)
            if rest {
                select(rest_idx, if or { (self.rest_pn, 1) } else { (1, 30) });
            }
            debug_assert!(rest_idx > 0 || rest || !or);
            let (mut pn, mut dn) = if or { (smallest, sum) } else { (sum, smallest) };
            let mut counter_refuted = false;
            if !or && pn == 0 {
                match self.finish_counter_check(b, key, &kids) {
                    Some(true) => {}
                    Some(false) => {
                        (pn, dn) = (INF, 0);
                        counter_refuted = true;
                    }
                    None => return (1, 1),
                }
            }
            if pn != INF && pn > self.stats.max_pn {
                self.stats.max_pn = pn;
            }
            if dn != INF && dn > self.stats.max_dn {
                self.stats.max_dn = dn;
            }
            if pn >= th_pn || dn >= th_dn || self.aborted.is_some() {
                if !or && dn == 0 && rest {
                    self.stats.deferred_defences_refuted += 1;
                }
                let work = (self.stats.nodes - n0).min(u32::MAX as u64) as u32;
                let independent = if dn == 0 && can_keep_refutation && self.aborted.is_none() {
                    let k = kids.borrow();
                    let is_unbounded = |c: &Child| {
                        let ck = b.key_after(c.mv as usize, side, child_side);
                        self.tt.has_unbounded_refutation(ck)
                    };
                    counter_refuted || if or {
                        k.pending.is_empty() && k.list.iter().all(is_unbounded)
                    } else {
                        k.list.iter().any(is_unbounded)
                    }
                } else {
                    false
                };
                if independent {
                    self.tt.store_unbounded_refutation(key, work);
                } else {
                    self.tt.store_at(key, pn, dn, work, amoves);
                }
                if previous.capacity() != 0 {
                    previous.clear();
                    self.child_lookup_pool.push(previous);
                }
                return (pn, dn);
            }
            let grow = |x: u32| -> u32 {
                if x >= PN_MAX {
                    INF
                } else {
                    let e = (x as f64 * (1.0 + self.opt.epsilon as f64)).ceil() as u64;
                    e.max(x as u64 + 1).min(INF as u64 - 1) as u32
                }
            };
            let (bp, bd) = best_value;
            let (cpn, cdn) = if or {
                let cpn = th_pn.min(grow(second));
                let cdn = if th_dn == INF || bd == INF {
                    INF
                } else {
                    (th_dn as u64 - dn.min(th_dn) as u64 + bd as u64).min(INF as u64 - 1) as u32
                };
                (cpn, cdn)
            } else {
                let cdn = th_dn.min(grow(second));
                let cpn = if th_pn == INF || bp == INF {
                    INF
                } else {
                    (th_pn as u64 - pn.min(th_pn) as u64 + bp as u64).min(INF as u64 - 1) as u32
                };
                (cpn, cdn)
            };
            if best == rest_idx {
                if or {
                    self.classify_batch(b, &kids, BATCH);
                } else {
                    self.classify_and_batch(b, &kids, DEFENCE_BATCH);
                }
                continue;
            }
            let (mv, kind) = {
                let k = kids.borrow();
                (k.list[best].mv as usize, k.list[best].kind)
            };
            if trace_selection {
                eprintln!(
                    "LL or={or} am={amoves} th=({th_pn},{th_dn}) node=({pn},{dn}) best={best} rest={rest} vals={:?} -> child th=({cpn},{cdn}) tt_after_child={:?}",
                    trace_values,
                    self.tt.get(b.key_after(mv, side, child_side))
                );
            }
            // 手数上限の重み(四=1、それ以外の脅し=2)。相手の四を止める手も数える
            // (数えないと問1・問3で遅くなった。VCT_FREEFORCED で数えない設定を試せる)
            let step = move_step(or, forced, kind, ws);
            if !or && !self.no_killer {
                self.hint = self.killers.get(&key).map(|&m| m as usize).or_else(|| {
                    let c = self.counter[mv];
                    (self.use_hist && self.use_counter && c != u8::MAX).then_some(c as usize)
                });
            }
            // 脅し状態の引き継ぎ: 四ノビ→止めの後の AND 節点で、四ノビ前の同じ受けの証明を当てはめる
            if !or && self.inherit {
                let ck = b.key_after(mv, side, child_side);
                if !self.tt.get(ck).is_some_and(|v| v.0 == 0) && self.try_inherit(b, mv) {
                    self.hint = None;
                    continue;
                }
            }
            let pair = if blocking {
                b.history().last().map(|&f| (f, mv as u8))
            } else {
                None
            };
            if let Some(pr) = pair {
                self.pairs.push(pr);
            }
            b.play(mv, side);
            // 計測: 防御側の四ノビ(受けが防御側の四)の部分木で使った節点数(入れ子は一番外側だけ数える)
            let def_four = !or && b.has_five_point(side);
            let n_four0 = self.stats.nodes;
            if def_four {
                self.in_four += 1;
            }
            let (cp, _) = self.mid(b, !or, cpn, cdn, amoves + step);
            if pair.is_some() {
                self.pairs.pop();
            }
            if def_four {
                self.in_four -= 1;
                if self.in_four == 0 {
                    self.stats.four_nodes += self.stats.nodes - n_four0;
                }
            }
            if or && cp == 0 {
                // この手で OR 節点が証明された: 浅いほど(残りの上限が大きいほど)重く
                let rem = self.cap.saturating_sub(amoves).min(12);
                self.history[mv] = self.history[mv].saturating_add(1 + rem * rem);
            }
            if !or && cp == 0 && self.use_sim {
                // simulation: この受けで見つけた勝ち方を、まだ証明できていない兄弟の受けで再現してみる
                let mut eb = self.sim_extract;
                if let Some(proof) = self.light_extract_or(b, &mut eb) {
                    b.undo();
                    let sibs: Vec<u8> = kids
                        .borrow()
                        .list
                        .iter()
                        .map(|c| c.mv)
                        .filter(|&m| m as usize != mv)
                        .collect();
                    for sm in sibs {
                        let ck = b.key_after(sm as usize, side, child_side);
                        if self.tt.get(ck).is_some_and(|v| v.0 == 0 || v.1 == 0) {
                            continue;
                        }
                        self.stats.sim_tries += 1;
                        self.sim_budget = self.sim_step;
                        b.play(sm as usize, side);
                        let ok = self.simulate_or(b, &proof);
                        b.undo();
                        if ok {
                            self.stats.sim_success += 1;
                        }
                        if self.aborted.is_some() {
                            break;
                        }
                    }
                    b.play(mv, side);
                }
            }
            if !or && cp == 0 && self.use_sim {
                b.undo();
                let list = kids.borrow().list.clone();
                let d = side;
                let proven = |s: &mut Self, b: &Board, m: u8| {
                    s.tt.get(b.key_after(m as usize, d, d.opp()))
                        .is_some_and(|v| v.0 == 0)
                };
                let fours: Vec<u8> = list
                    .iter()
                    .filter(|c| flags4(b, c.mv as usize, d).iter().any(|&f| f & FOUR != 0))
                    .map(|c| c.mv)
                    .collect();
                let others_done = list
                    .iter()
                    .filter(|c| !fours.contains(&c.mv))
                    .all(|c| proven(self, b, c.mv));
                if others_done && fours.iter().any(|&m| !proven(self, b, m)) {
                    if let Some(partial) = self.light_extract_and_partial(b, &list) {
                        for &w in &fours {
                            if proven(self, b, w) {
                                continue;
                            }
                            self.stats.sim_tries += 1;
                            self.sim_budget = self.sim_step;
                            b.play(w as usize, d);
                            let ok = self.simulate_after_four(b, &partial);
                            b.undo();
                            if ok {
                                self.stats.sim_success += 1;
                            }
                        }
                    }
                }
                b.play(mv, side);
            }
            if !or && cp == 0 {
                // 受け mv に勝てた応手を記録して、兄弟の受けで先に試す(キラー)
                if let Some(Eval::Children(gk)) = self.evals.get(&b.key(self.att)).cloned() {
                    let list = gk.borrow().list.clone();
                    for c in list {
                        let k2 = b.key_after(c.mv as usize, self.att, self.att.opp());
                        if self.tt.get(k2).is_some_and(|v| v.0 == 0) {
                            self.killers.insert(key, c.mv);
                            self.counter[mv] = c.mv;
                            break;
                        }
                    }
                }
            }
            self.hint = None;
            b.undo();
        }
    }

    // ---- simulation(§5 の拡張): 兄弟の受けで見つけた勝ち方を使い回す ----

    /// 置換表と展開キャッシュだけから部分証明木を取り出す(再探索しない)。取れなければ None。
    fn light_extract_or(&mut self, b: &mut Board, budget: &mut u32) -> Option<OrProof> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        let a = self.att;
        match self.evals.get(&b.key(a)).cloned()? {
            Eval::Proven(Reason::Vcf(l)) => Some(OrProof::Vcf(l)),
            Eval::Children(kids) => {
                let list = kids.borrow().list.clone();
                for c in list {
                    let ck = b.key_after(c.mv as usize, a, a.opp());
                    if self.tt.get(ck).is_some_and(|v| v.0 == 0) {
                        b.play(c.mv as usize, a);
                        let r = self.light_extract_and(b, budget);
                        b.undo();
                        return r.map(|replies| OrProof::Move {
                            mv: c.mv as usize,
                            kind: c.kind.unwrap_or(ThreatKind::Fukumi),
                            replies,
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn light_extract_and(&mut self, b: &mut Board, budget: &mut u32) -> Option<AndProof> {
        let d = self.att.opp();
        match self.evals.get(&b.key(d)).cloned()? {
            Eval::Proven(Reason::Win(f)) => Some(AndProof::Win(f)),
            Eval::Proven(_) => Some(AndProof::Replies(Vec::new().into())),
            Eval::Children(kids) => {
                if kids.borrow().and_pending.is_some() || kids.borrow().counter_pending {
                    return None;
                }
                let list = kids.borrow().list.clone();
                let mut v = Vec::new();
                for c in list {
                    b.play(c.mv as usize, d);
                    let r = self.light_extract_or(b, budget);
                    b.undo();
                    v.push((c.mv as usize, r?));
                }
                Some(AndProof::Replies(v.into()))
            }
            Eval::Disproven { .. } => None,
        }
    }

    /// OR節点の子に手 m があるようにする(未分類なら分類する)。脅しでなければ false。
    fn ensure_child(&mut self, b: &mut Board, kids: &Rc<RefCell<Kids>>, m: usize) -> bool {
        if kids.borrow().list.iter().any(|c| c.mv as usize == m) {
            return true;
        }
        let pos = kids.borrow().pending.iter().position(|&x| x as usize == m);
        let Some(i) = pos else { return false };
        {
            let mut k = kids.borrow_mut();
            let x = k.pending.remove(i);
            k.pending.push(x); // 末尾 = 次に分類
        }
        self.classify_batch(b, kids, 1);
        kids.borrow().list.iter().any(|c| c.mv as usize == m)
    }

    /// 部分証明 proof が局面 b(攻め側の手番)でも通るかを確かめ、通れば通過した節点を証明済みとして記録する。
    fn simulate_or(&mut self, b: &mut Board, proof: &OrProof) -> bool {
        let a = self.att;
        let key = b.key(a);
        if self.tt.get(key).is_some_and(|v| v.0 == 0) {
            return true;
        }
        if self.sim_budget == 0 || self.aborted.is_some() {
            return false;
        }
        self.sim_budget -= 1;
        let ok = match self.evaluate(b, true, key) {
            Eval::Proven(_) => true,
            Eval::Disproven { .. } => false,
            Eval::Children(kids) => match proof {
                OrProof::Vcf(_) => false,
                OrProof::Move { mv, replies, .. } => {
                    let mv = *mv;
                    if b.is_empty(mv) && self.ensure_child(b, &kids, mv) {
                        b.play(mv, a);
                        let r = self.simulate_and(b, replies);
                        b.undo();
                        r
                    } else {
                        false
                    }
                }
            },
        };
        if ok {
            self.tt.store(key, 0, INF, 1);
        }
        ok
    }

    fn simulate_and(&mut self, b: &mut Board, replies: &AndProof) -> bool {
        let d = self.att.opp();
        let key = b.key(d);
        if self.tt.get(key).is_some_and(|v| v.0 == 0) {
            return true;
        }
        if self.sim_budget == 0 || self.aborted.is_some() {
            return false;
        }
        self.sim_budget -= 1;
        let ok = match self.evaluate(b, false, key) {
            Eval::Proven(_) => true,
            Eval::Disproven { .. } => false,
            Eval::Children(kids) => {
                self.classify_and_batch(b, &kids, usize::MAX);
                let list = kids.borrow().list.clone();
                let mut all = true;
                for c in list {
                    let dd = c.mv as usize;
                    let d_four = flags4(b, dd, d).iter().any(|&f| f & FOUR != 0);
                    b.play(dd, d);
                    let r = match replies {
                        AndProof::Replies(v) => {
                            // 同じ受けの勝ち方があればそれを、なければ他の受けの勝ち方を順に試す
                            let same = v.iter().find(|(x, _)| *x == dd).map(|(_, p)| p);
                            let mut r = same.is_some_and(|p| self.simulate_or(b, p));
                            if !r && d_four {
                                // 四ノビ: 止めた後の局面で、この AND 節点の証明をそのまま当てはめる
                                r = self.simulate_after_four(b, replies);
                            }
                            if !r {
                                for (x, p) in v.iter() {
                                    if *x != dd && self.simulate_or(b, p) {
                                        r = true;
                                        break;
                                    }
                                }
                            }
                            if !r {
                                // 証明に無い受け: その局面自体が展開で証明済み(VCFなど)になるか
                                let k2 = b.key(self.att);
                                r = matches!(self.evaluate(b, true, k2), Eval::Proven(_));
                            }
                            r
                        }
                        AndProof::Win(_) => false,
                    };
                    b.undo();
                    if !r {
                        all = false;
                        break;
                    }
                }
                all && self.finish_counter_check(b, key, &kids) == Some(true)
            }
        };
        if ok {
            self.tt.store(key, 0, INF, 1);
        }
        ok
    }

    /// 防御側が四を打った直後の局面(攻め側の手番)で、攻め側が止め、その後の AND 節点を
    /// 部分証明 replies(四を打つ前の AND 節点の証明)で再現する。
    fn simulate_after_four(&mut self, b: &mut Board, replies: &AndProof) -> bool {
        let a = self.att;
        let key = b.key(a);
        if self.tt.get(key).is_some_and(|v| v.0 == 0) {
            return true;
        }
        if self.sim_budget == 0 || self.aborted.is_some() {
            return false;
        }
        self.sim_budget -= 1;
        let ok = match self.evaluate(b, true, key) {
            Eval::Proven(_) => true,
            Eval::Disproven { .. } => false,
            Eval::Children(kids) => {
                let dfives = five_points_all(b, a.opp());
                if dfives.len() != 1 || !self.ensure_child(b, &kids, dfives[0]) {
                    false // 止める手が脅しでない(厳密定義)
                } else {
                    b.play(dfives[0], a);
                    let r = self.simulate_and(b, replies);
                    b.undo();
                    r
                }
            }
        };
        if ok {
            self.tt.store(key, 0, INF, 1);
        }
        ok
    }

    /// AND節点の、証明済みの子だけからなる部分証明(四ノビ以外がすべて証明済みのとき用)。
    fn light_extract_and_partial(&mut self, b: &mut Board, list: &[Child]) -> Option<AndProof> {
        let d = self.att.opp();
        let mut v = Vec::new();
        let mut budget = self.sim_extract;
        for c in list {
            let ck = b.key_after(c.mv as usize, d, self.att);
            if !self.tt.get(ck).is_some_and(|x| x.0 == 0) {
                continue;
            }
            b.play(c.mv as usize, d);
            let r = self.light_extract_or(b, &mut budget);
            b.undo();
            v.push((c.mv as usize, r?));
        }
        (!v.is_empty()).then_some(AndProof::Replies(v.into()))
    }

    /// 開発用: AND節点(防御側の手番)の子(本物の受け)を返す。
    pub fn debug_and_children(&mut self, b: &mut Board) -> Option<Vec<usize>> {
        let key = b.key(self.att.opp());
        match self.evaluate(b, false, key) {
            Eval::Children(k) => {
                self.classify_and_batch(b, &k, usize::MAX);
                Some(k.borrow().list.iter().map(|c| c.mv as usize).collect())
            }
            Eval::Proven(_) => Some(vec![]),
            Eval::Disproven { .. } => None,
        }
    }

    /// 開発用: OR節点の子(全候補を分類した後)を初期証明数の順で返す。
    pub fn debug_or_children(&mut self, b: &mut Board) -> Vec<(usize, Option<ThreatKind>, u32)> {
        self.root_history_len = b.history().len();
        let key = b.key(self.att);
        match self.evaluate(b, true, key) {
            Eval::Children(k) => {
                while !k.borrow().pending.is_empty() {
                    self.classify_batch(b, &k, BATCH);
                }
                k.borrow()
                    .list
                    .iter()
                    .map(|c| (c.mv as usize, c.kind, c.pn0))
                    .collect()
            }
            Eval::Proven(_) => vec![(usize::MAX, None, 0)],
            Eval::Disproven { .. } => vec![],
        }
    }

    // ---- 証明木の抽出 ----
    /// 探索と同じ制限時間の中で証明木を抽出できるようにする。
    pub fn prepare_extraction(&mut self) {
        // 証明木の取り出しや検証中の盤面は、探索中の分岐として表示しない。
        self.opt.observer = None;
        self.vcf.set_observer(None, self.root_history_len, self.att);
        self.aborted = None;
        // 取り出し中に証明し直すときは手数上限を外す(simulation などで上限より長い証明が
        // 記録されていることがある)。上限つきの反証は無効になるので置換表から消す
        self.cap = u32::MAX;
        self.tt.retain_proven();
    }

    fn ensure_proven(&mut self, b: &mut Board, or: bool, amoves: u32) -> bool {
        let side = if or { self.att } else { self.att.opp() };
        if self.tt.get(b.key(side)).is_some_and(|v| v.0 == 0) {
            return true;
        }
        // 置換表から消えた場合は再探索
        self.mid(b, or, INF, INF, amoves).0 == 0
    }

    pub fn extract_or(&mut self, b: &mut Board, amoves: u32) -> Option<OrProof> {
        self.extracted.clear();
        let result = self.extract_or_shared(b, amoves);
        self.extracted.clear();
        result
    }

    pub(crate) fn extraction_abort(&mut self) -> Option<Outcome> {
        self.check_abort();
        self.aborted
    }

    fn extract_or_shared(&mut self, b: &mut Board, amoves: u32) -> Option<OrProof> {
        if self.extraction_abort().is_some() {
            return None;
        }
        let cells = *b.cells();
        if let Some(proof) = self.extracted.get(&cells) {
            return Some(proof.clone());
        }
        let proof = self.build_or_proof(b, amoves)?;
        self.extracted.insert(cells, proof.clone());
        Some(proof)
    }

    fn build_or_proof(&mut self, b: &mut Board, amoves: u32) -> Option<OrProof> {
        let key = b.key(self.att);
        let tr = dbg_env().trace_extract;
        match self.evaluate(b, true, key) {
            Eval::Proven(Reason::Vcf(l)) => Some(OrProof::Vcf(l)),
            e @ (Eval::Proven(_) | Eval::Disproven { .. }) => {
                if tr {
                    eprintln!(
                        "EXTRACT OR fail depth={amoves} eval={} tt={:?} cells={:?}",
                        if matches!(e, Eval::Disproven { .. }) {
                            "disproven"
                        } else {
                            "proven-other"
                        },
                        self.tt.get(key),
                        b.cells().to_vec()
                    );
                }
                None
            }
            Eval::Children(kids) => {
                let a = self.att;
                // 展開キャッシュが消えて作り直された節点では、証明に使った子がまだ未分類のことがある
                let proven_in = |s: &mut Self, b: &Board, l: &[Child]| {
                    l.iter().any(|c| {
                        s.tt.get(b.key_after(c.mv as usize, a, a.opp()))
                            .is_some_and(|v| v.0 == 0)
                    })
                };
                let l0 = kids.borrow().list.clone();
                if !proven_in(self, b, &l0) {
                    let n = kids.borrow().pending.len();
                    if n > 0 {
                        self.classify_batch(b, &kids, n);
                    }
                }
                let list = kids.borrow().list.clone();
                for c in list.iter() {
                    let ck = b.key_after(c.mv as usize, a, a.opp());
                    if self.tt.get(ck).is_some_and(|v| v.0 == 0) {
                        b.play(c.mv as usize, a);
                        let r = self.extract_and(b, amoves + 1);
                        b.undo();
                        let kind = c.kind.unwrap_or_else(|| self.reclassify(b, c.mv as usize));
                        return r.map(|replies| OrProof::Move {
                            mv: c.mv as usize,
                            kind,
                            replies,
                        });
                    }
                }
                // 証明済みの子が置換表から追い出されていたら、子を順に証明し直す
                for c in list.iter() {
                    b.play(c.mv as usize, a);
                    let r = if self.ensure_proven(b, false, amoves + 1) {
                        self.extract_and(b, amoves + 1)
                    } else {
                        None
                    };
                    b.undo();
                    if let Some(replies) = r {
                        let kind = c.kind.unwrap_or_else(|| self.reclassify(b, c.mv as usize));
                        return Some(OrProof::Move {
                            mv: c.mv as usize,
                            kind,
                            replies,
                        });
                    }
                }
                if tr {
                    eprintln!(
                        "EXTRACT OR no proven child depth={amoves} kids={} tt={:?} cells={:?}",
                        list.len(),
                        self.tt.get(key),
                        b.cells().to_vec()
                    );
                }
                None
            }
        }
    }

    fn reclassify(&mut self, b: &mut Board, m: usize) -> ThreatKind {
        match classify(b, self.att, m, &mut self.vcf, self.opt.vcf_budget as u64) {
            Classified::Threat(k, _) => k,
            _ => ThreatKind::Fukumi,
        }
    }

    fn extract_and(&mut self, b: &mut Board, amoves: u32) -> Option<AndProof> {
        let d = self.att.opp();
        let key = b.key(d);
        match self.evaluate(b, false, key) {
            Eval::Proven(Reason::Win(f)) => Some(AndProof::Win(f)),
            Eval::Proven(_) => Some(AndProof::Replies(Vec::new().into())),
            Eval::Disproven { .. } => None,
            Eval::Children(kids) => {
                let mut v = Vec::new();
                self.classify_and_batch(b, &kids, usize::MAX);
                let list = kids.borrow().list.clone();
                for c in list.iter() {
                    b.play(c.mv as usize, d);
                    let ok = self.ensure_proven(b, true, amoves);
                    let r = if ok { self.extract_or_shared(b, amoves) } else { None };
                    b.undo();
                    v.push((c.mv as usize, r?));
                }
                Some(AndProof::Replies(v.into()))
            }
        }
    }
}

#[cfg(test)]
#[test]
fn pending_counter_blocks_and_proof_until_checked() {
    let mut solver = Solver::new(
        Color::Black,
        SolveOptions {
            tt_entries_log2: 4,
            time_limit: Duration::from_secs(30),
            ..SolveOptions::default()
        },
        Arc::new(AtomicBool::new(false)),
    );
    let mut board = Board::new();
    for (white_four, expected) in [(false, (0, INF)), (true, (INF, 0))] {
        if white_four {
            for p in 110..114 {
                board.play(p, Color::White);
            }
        }
        let key = board.key(Color::White);
        solver.evals.insert(
            key,
            Eval::Children(Rc::new(RefCell::new(Kids {
                and_pending: None,
                list: Vec::new(),
                pending: Vec::new(),
                counter_pending: true,
            }))),
        );
        assert_eq!(solver.mid(&mut board, false, INF, INF, 0), expected);
    }
    board.undo();
    let key = board.key(Color::White);
    solver.evals.insert(
        key,
        Eval::Children(Rc::new(RefCell::new(Kids {
            and_pending: None,
            list: Vec::new(),
            pending: Vec::new(),
            counter_pending: true,
        }))),
    );
    solver.cancel.store(true, Ordering::Relaxed);
    assert_eq!(solver.mid(&mut board, false, INF, INF, 0), (1, 1));
    assert_eq!(solver.tt.get(key), None);
}

/// VCF 手順 line が、防御側の石1つで崩れうる点の集合(この外への受けでは手順がそのまま通る)。
/// 手順の点・終端の点 ∪ 止め点を通る線上で攻め側の石がなく防御側の石が2個以上ある5マス窓
/// (受けと止め点で防御側の四ができる)∪ 白の攻めでは止め点の線上 ±5(黒の禁手性が変わりうる)。
/// 防御手の超集合 D(§5.3-2): VCF関連点を通る4本の線上 ±5 の空点 ∪ 防御側が四を作れる点
/// ∪ 禁手が関わる点。
pub(crate) fn defence_superset_of(b: &Board, att: Color, line: &VcfLine) -> Vec<usize> {
    defence_superset_with(b, att, line, &forbidden_closure(b, att, line))
}

/// defence_superset_of の、forbidden_closure を計算済みの版。
fn defence_superset_with(b: &Board, att: Color, line: &VcfLine, closure: &[usize]) -> Vec<usize> {
    let g = geom();
    let mut mark = b.four_bits(att.opp());
    for r in line.relevant_points() {
        crate::vcf::or_zone(&mut mark, &g.near5[r]);
    }
    for &q in closure {
        mark[q >> 6] |= 1 << (q & 63);
    }
    crate::board::bits_iter(mark).filter(|&p| b.is_empty(p)).collect()
}

pub fn line_influence(b: &Board, a: Color, line: &VcfLine) -> crate::vcf::Zone {
    line_influence_with(b, a, line, &forbidden_closure(b, a, line))
}

/// line_influence の探索用: 禁手の依存範囲を、盤を複製せずに b の上で打って戻して求める。
fn line_influence_mut(b: &mut Board, a: Color, line: &VcfLine) -> crate::vcf::Zone {
    let closure = forbidden_closure_mut(b, a, line);
    line_influence_with(b, a, line, &closure)
}

/// line_influence の、forbidden_closure を計算済みの版。
fn line_influence_with(b: &Board, a: Color, line: &VcfLine, closure: &[usize]) -> crate::vcf::Zone {
    let g = geom();
    let mut z = [0u64; 4];
    let set = |q: usize, z: &mut crate::vcf::Zone| z[q >> 6] |= 1 << (q & 63);
    for p in line.relevant_points() {
        set(p, &mut z);
    }
    // 黒の禁手が絡む点は、三の達四点の禁手性を通じて2段先の石まで影響する
    for &q in closure {
        set(q, &mut z);
    }
    // 各止め点の時点で盤上にある石だけで数える(後の手の石はまだ無い)
    let dcell = crate::board::cell_of(a.opp());
    let acell = crate::board::cell_of(a);
    let mut stops: Vec<(usize, usize)> = line
        .moves
        .iter()
        .enumerate()
        .filter(|(i, _)| i % 2 == 1)
        .map(|(i, &m)| (i, m))
        .collect();
    if let Finish::ForbiddenStop(s) = line.finish {
        stops.push((line.moves.len(), s));
    }
    for &(si, s) in &stops {
        let placed = &line.moves[..si.min(line.moves.len())];
        let is_a = |q: usize| b.get(q) == acell || placed.iter().step_by(2).any(|&m| m == q);
        let is_d =
            |q: usize| b.get(q) == dcell || placed.iter().skip(1).step_by(2).any(|&m| m == q);
        for dir in 0..4 {
            let (l, pos) = g.line_of[s][dir];
            if l == NO_LINE {
                continue;
            }
            let len = g.line_len[l as usize] as i32;
            for st in (pos as i32 - 4).max(0)..=(pos as i32).min(len - 5) {
                let cells: [usize; 5] =
                    std::array::from_fn(|i| g.line_cells[l as usize][st as usize + i] as usize);
                let has_a = cells.iter().any(|&q| is_a(q));
                let nd = cells.iter().filter(|&&q| q != s && is_d(q)).count();
                if !has_a && nd >= 2 {
                    for &q in &cells {
                        set(q, &mut z);
                    }
                }
            }
            if a == Color::White {
                for k in -5i32..=5 {
                    let i = pos as i32 + k;
                    if (0..len).contains(&i) {
                        set(g.line_cells[l as usize][i as usize] as usize, &mut z);
                    }
                }
            }
        }
    }
    z
}

/// 手順の中で黒の禁手判定が関わる点(禁手で止められない止め点、禁手の候補になった黒の着手)。
/// 禁手は「三の達四点が禁手かどうか」で再帰するので、相手の石1つがこれらの点を通る線の外からでも
/// 結果を変えうる(例: 黒の受けが、白の止め点の三三を構成する三の達四点の禁手を解く)。
fn forbidden_sensitive_needed(a: Color, line: &VcfLine) -> bool {
    matches!(line.finish, Finish::ForbiddenStop(_)) || (a == Color::Black && !line.moves.is_empty())
}

/// forbidden_sensitive を b の上で手順を打って戻して求める(b は元に戻る)。
fn forbidden_sensitive_mut(b: &mut Board, a: Color, line: &VcfLine) -> Vec<usize> {
    let mut v = Vec::new();
    if !forbidden_sensitive_needed(a, line) {
        return v;
    }
    // 黒の着手だけを調べればよい。黒の禁手候補を見るのは黒が手順で打つ点だけ
    let black_moves = a == Color::Black || line.moves.len() >= 2;
    if black_moves {
        for (i, &m) in line.moves.iter().enumerate() {
            let c = if i % 2 == 0 { a } else { a.opp() };
            if c == Color::Black && crate::forbidden::may_be_forbidden(b, m) {
                v.push(m);
            }
            b.play(m, c);
        }
        for _ in 0..line.moves.len() {
            b.undo();
        }
    }
    if let Finish::ForbiddenStop(s) = line.finish {
        v.push(s);
    }
    v
}

/// forbidden_sensitive の各点から、線上 ±5 を2段たどった点の集合(禁手性の依存範囲の上位集合)。
fn forbidden_closure(b: &Board, a: Color, line: &VcfLine) -> Vec<usize> {
    if !forbidden_sensitive_needed(a, line) {
        return Vec::new();
    }
    let mut bb = b.clone();
    forbidden_closure_mut(&mut bb, a, line)
}

/// forbidden_closure を、盤を複製せずに b の上で求める(b は元に戻る)。
fn forbidden_closure_mut(b: &mut Board, a: Color, line: &VcfLine) -> Vec<usize> {
    let sens = forbidden_sensitive_mut(b, a, line);
    if sens.is_empty() {
        return Vec::new();
    }
    let g = geom();
    let mut l1 = [0; 4];
    for p in sens {
        crate::vcf::or_zone(&mut l1, &g.near5[p]);
    }
    let mut l2 = l1;
    for q in crate::board::bits_iter(l1) {
        if b.is_empty(q) {
            crate::vcf::or_zone(&mut l2, &g.near5[q]);
        }
    }
    crate::board::bits_iter(l2).collect()
}

/// 攻め側が m に打った後(四なら防御側が止めた後)の火力。
pub(crate) fn fire_after(b: &mut Board, a: Color, m: usize) -> u32 {
    b.play(m, a);
    let result = fire_after_play(b, a, m);
    b.undo();
    result
}

fn fire_after_play(b: &mut Board, a: Color, m: usize) -> u32 {
    let mut st = Vec::new();
    crate::vcf::five_points_near(b, m, a, &mut st);
    if st.len() == 1 {
        b.play(st[0], a.opp());
        let f = firepower(b, a);
        b.undo();
        f
    } else {
        firepower(b, a)
    }
}

/// 局面の攻め側 a の火力 P(§5.4.1 の簡易版): 四を打てる点・三を打てる点の数から、防御側の反撃力を引く。
pub(crate) fn firepower(b: &Board, a: Color) -> u32 {
    let d = a.opp();
    let g = geom();
    // 点の集合: 四を打てる点・三を打てる点・四か三の方向が1つ以上/2つ以上の点・相手の四か三の点
    let [mut four, mut three, mut one, mut two, mut opp] = [[0u64; 4]; 5];
    for l in 0..crate::geom::NUM_LINES {
        let [a4, a3] = b.line_four_three(l, a);
        let [d4, d3] = b.line_four_three(l, d);
        let mut m = a4 | a3 | d4 | d3;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            let q = g.line_cells[l][i] as usize;
            let (w, s) = (q >> 6, q & 63);
            let bit = |x: u16| ((x >> i) as u64 & 1) << s;
            four[w] |= bit(a4);
            three[w] |= bit(a3);
            two[w] |= one[w] & bit(a4 | a3);
            one[w] |= bit(a4 | a3);
            opp[w] |= bit(d4 | d3);
        }
    }
    let count = |z: &[u64; 4]| z.iter().map(|w| w.count_ones() as i32).sum::<i32>();
    let n4 = count(&four);
    let n3 = count(&three) + 4 * count(&two); // 連携点(四三・三三など)は4点分を足す
    let o = count(&opp);
    (10 * n4 + 6 * n3 - 4 * o).max(0) as u32
}

fn first_vcf_attack(line: &VcfLine) -> Option<usize> {
    line.moves.first().copied().or(match &line.finish {
        Finish::Five(p) => Some(*p),
        _ => None,
    })
}

fn defence_dn(b: &Board, a: Color, m: usize, flags: [u8; 4], line: &VcfLine, fire: u32) -> u32 {
    let direct = first_vcf_attack(line) == Some(m) || match &line.finish {
        Finish::Five(p) | Finish::ForbiddenStop(p) => *p == m,
        Finish::DoubleFour(points) => points.contains(&m),
    };
    let d = a.opp();
    let counter_three = flags.iter().any(|&f| f & THREE != 0);
    let counter_twos = !counter_three
        && extra_flags4(b, m, d).iter().filter(|&&f| f & OPEN_TWO != 0).count() >= 2;
    (1 + fire / 8)
        .saturating_sub(u32::from(direct) + u32::from(counter_three || counter_twos))
        .clamp(1, 30)
}

/// これ以上の候補は初回に分類する(四・活三)。
const STRONG: i32 = 300;

/// 候補の静的な有望度(並べ替え専用)。
pub(crate) fn static_score(b: &Board, m: usize, a: Color) -> i32 {
    let f = flags4(b, m, a);
    let ex = extra_flags4(b, m, a);
    let fours = f.iter().filter(|&&x| x & FOUR != 0).count();
    let threes = f.iter().filter(|&&x| x & THREE != 0).count();
    let sleeps = ex.iter().filter(|&&x| x & SLEEP_THREE != 0).count();
    let twos = ex.iter().filter(|&&x| x & OPEN_TWO != 0).count();
    let weak = sleeps + twos;
    if fours != 0 && (fours >= 2 || threes != 0 || weak != 0 || f.iter().any(|&x| x & FOUR2 != 0)) {
        return 1000 + 50 * (fours + threes + weak) as i32;
    }
    if threes != 0 {
        return 320 + 20 * (threes + weak - 1) as i32;
    }
    if fours != 0 {
        // 四は VCF 探索なしで分類できるため STRONG に残し、BATCH 枠を奪わないようにする
        return STRONG;
    }
    let (base, max) = if sleeps >= 2 {
        (240, 270)
    } else if sleeps >= 1 && twos >= 1 {
        (190, 220)
    } else if sleeps == 1 {
        (110, 140)
    } else if twos >= 2 {
        (90, 109)
    } else if twos == 1 {
        (40, 70)
    } else {
        (0, 30)
    };
    let blocks = flags4(b, m, a.opp()).iter().any(|&x| x & (FOUR | THREE) != 0);
    (base + if blocks { 30 } else { 0 }).min(max)
}

/// 枝刈りモード用の静的有望度: 過密盤面の眠二(CLOSED_TWO)に小さな非ゼロ点を与え、
/// 活二(40)や相手の四・三阻害(30)の順位を崩さずに完全孤立点(0点)だけを切り落とす。
fn static_score_pruned(b: &Board, m: usize, a: Color) -> i32 {
    let base = static_score(b, m, a);
    if base > 0 {
        return base;
    }
    let ex = extra_flags4(b, m, a);
    let closed = ex.iter().filter(|&&x| x & CLOSED_TWO != 0).count();
    if closed >= 2 {
        15
    } else if closed == 1 {
        5
    } else {
        0
    }
}

/// 初期証明数(§5.4.3 の概算版): 四=1、活三=3、ミセ手=4、フクミ手=6 を、連携の多さで少し下げる。
pub(crate) fn initial_pn(k: ThreatKind, b: &Board, m: usize, a: Color) -> u32 {
    let f = flags4(b, m, a);
    // 四・三(と三の候補)になる方向の数。単独の四ノビは手数を使うだけで後に残らないことが多い
    let fours = f.iter().filter(|&&x| x & FOUR != 0).count() as u32;
    let others = f
        .iter()
        .filter(|&&x| x & FOUR == 0 && x & (THREE | crate::pattern::MAYBE3) != 0)
        .count() as u32;
    let plain_four: u32 = dbg_env().plain4;
    match k {
        ThreatKind::Four if fours >= 2 => 1,
        ThreatKind::Four if others >= 1 => 2,
        ThreatKind::Four => plain_four,
        ThreatKind::OpenThree => (6u32).saturating_sub(2 * others.min(2)).max(2),
        ThreatKind::Mise => (8u32).saturating_sub(2 * others.min(2)).max(3),
        ThreatKind::Fukumi => 12,
    }
}
