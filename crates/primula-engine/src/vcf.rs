//! VCF探索(§4)。攻め側は四だけ、防御側は止め点に強制。深さ上限なし + 置換表 + ノード予算。
//!
//! 攻め側は黒・白のどちらでもよい(§0.1)。
//! - 黒の攻め: 禁手の点には四を打てない。五は正確に5。
//! - 白の攻め: 黒の止め点が黒の禁手なら白の勝ち。

use crate::board::{bits_iter, Board, Color};
use crate::forbidden::ForbiddenCache;
use crate::geom::xy;
use crate::pattern::{flags4, FIVE, FOUR, THREE};

/// VCF の勝ち方(手順の終端)。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Finish {
    /// 攻め側がこの点に五を打つ。
    Five(usize),
    /// 最後の四の止め点が2つ以上(棒四・四四)。
    DoubleFour(Vec<usize>),
    /// 最後の四の唯一の止め点が黒(防御側)の禁手。
    ForbiddenStop(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VcfLine {
    /// 攻め・受けの交互の手(攻め側の手から始まる。空なら即 Finish)。
    pub moves: Vec<usize>,
    pub finish: Finish,
}

impl VcfLine {
    /// 防御手生成(§5.3)用の関連点: 手順の全点と終端の点。
    pub fn relevant_points(&self) -> Vec<usize> {
        let mut v = self.moves.clone();
        match &self.finish {
            Finish::Five(p) | Finish::ForbiddenStop(p) => v.push(*p),
            Finish::DoubleFour(ps) => v.extend(ps),
        }
        v
    }
    /// 攻め側の手数(終端の五を含む)。
    pub fn attacker_moves(&self) -> usize {
        self.moves.len().div_ceil(2) + matches!(self.finish, Finish::Five(_)) as usize
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VcfResult {
    Found(VcfLine),
    NotFound,
    /// ノード予算切れ。
    Unknown,
}

impl VcfResult {
    pub fn is_found(&self) -> bool {
        matches!(self, VcfResult::Found(_))
    }
}

/// 色 c が空点 p に打つと五か(黒は正確に5。五は禁手より優先)。
#[inline]
pub fn makes_five(b: &Board, p: usize, c: Color) -> bool {
    flags4(b, p, c).iter().any(|&f| f & FIVE != 0)
}

/// 点 p を通る4本の線上 ±4 にある、色 c の五の点。
#[inline]
pub fn five_points_near(b: &Board, p: usize, c: Color, out: &mut Vec<usize>) {
    b.five_points_near(p, c, out);
}

/// 空点 m に色 c の四を打った後の、五の点(防御側が止める点)。盤には置かずに求める。
/// m の前に c の五の点がないこと。このとき、置いてから `five_points_near` で求めた結果と同じ。
#[inline]
pub(crate) fn four_stops(b: &Board, m: usize, c: Color, out: &mut Vec<usize>) {
    let mut dirs = 0u8;
    for (d, f) in flags4(b, m, c).into_iter().enumerate() {
        if f & FOUR != 0 {
            dirs |= 1 << d;
        }
    }
    b.five_points_if(m, c, dirs, out);
}

/// VCF不詰の局面の表(直接写像, 衝突したら上書き)。全消去しないので長い探索でも結果を失いにくい。
pub struct NoVcfTable {
    /// [キー, 領域4語]。同じ項目のキーと領域を隣に置き、当たったときのキャッシュミスを1回にする
    t: Vec<[u64; 5]>,
    mask: usize,
    pub len: usize,
}

impl Default for NoVcfTable {
    fn default() -> Self {
        Self::new(16)
    }
}

impl NoVcfTable {
    pub fn new(log2: u8) -> Self {
        let n = 1usize << log2;
        NoVcfTable {
            t: vec![[0; 5]; n],
            mask: n - 1,
            len: 0,
        }
    }

    #[inline]
    fn slot(&self, key: u64) -> usize {
        (key ^ (key >> 29)) as usize & self.mask
    }
    #[inline]
    pub fn get(&self, key: u64) -> Option<Zone> {
        let [k, z @ ..] = &self.t[self.slot(key)];
        (*k == key && key != 0).then_some(*z)
    }
    #[inline]
    pub fn insert(&mut self, key: u64, z: Zone) {
        let i = self.slot(key);
        let e = &mut self.t[i];
        if e[0] == 0 {
            self.len += 1;
        }
        *e = [key, z[0], z[1], z[2], z[3]];
    }
}

/// 225bit の点集合。
pub type Zone = [u64; 4];

#[inline]
pub(crate) fn or_zone(a: &mut Zone, b: &Zone) {
    for i in 0..4 {
        a[i] |= b[i];
    }
}

#[inline]
pub fn zone_contains(z: &Zone, p: usize) -> bool {
    z[p >> 6] & (1 << (p & 63)) != 0
}

/// 点 p を通る4本の線上 ±5 の点。
#[inline]
fn lines5(p: usize) -> &'static Zone {
    &crate::geom::geom().near5[p]
}

/// 線1本の関連領域(線上の位置のマスク)。
#[inline]
pub(crate) fn line_zone(a: u16, o: u16, len: u32) -> u16 {
    // 各ビットで、その位置から始まる5マス窓が石数の閾値に達したかを並列に判定する。
    let (mut a1, mut a2) = (a, 0);
    let (mut o1, mut o2, mut o3) = (o, 0, 0);
    for shift in 1..5 {
        let aw = a >> shift;
        let ow = o >> shift;
        a2 |= a1 & aw;
        a1 |= aw;
        o3 |= o2 & ow;
        o2 |= o1 & ow;
        o1 |= ow;
    }
    let starts = ((a2 & !o1) | (o3 & !a1)) & ((1 << (len - 4)) - 1);
    let m = starts | (starts << 1) | (starts << 2) | (starts << 3) | (starts << 4);
    m & !(a | o)
}

#[cfg(test)]
#[test]
fn line_zone_matches_window_scan() {
    let mut rng = 1u32;
    for len in 5..=15 {
        let line_mask = (1u16 << len) - 1;
        for _ in 0..4096 {
            rng = rng.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let a = (rng >> 16) as u16 & line_mask;
            let o = rng as u16 & line_mask & !a;
            let mut expected = 0;
            for start in 0..=len - 5 {
                let window = 0x1f << start;
                if (o & window == 0 && (a & window).count_ones() >= 2)
                    || (a & window == 0 && (o & window).count_ones() >= 3)
                {
                    expected |= window;
                }
            }
            assert_eq!(line_zone(a, o, len), expected & !(a | o));
        }
    }
}

/// 節点 N の関連領域(VCF不詰の証明が変わりうる点の上位集合):
/// 防御側の石のない5マス窓で攻め側の石が2個以上 ∪ 攻め側の石のない5マス窓で防御側の石が3個以上。
pub fn zone_of(b: &Board, att: Color) -> Zone {
    let g = crate::geom::geom();
    let mut z = [0u64; 4];
    for l in 0..crate::geom::NUM_LINES {
        let [bb, wb] = b.line_bits(l);
        let (a, o) = match att {
            Color::Black => (bb, wb),
            Color::White => (wb, bb),
        };
        if a.count_ones() < 2 && o.count_ones() < 3 {
            continue;
        }
        let mut m = line_zone(a, o, g.line_len[l] as u32);
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            let q = g.line_cells[l][i] as usize;
            z[q >> 6] |= 1 << (q & 63);
        }
    }
    z
}

/// zone_of の線ごとキャッシュ版(VCF の各節点で変わる線は4本だけなので)。
/// 線ごとの寄与(線上の位置のマスク)と、点ごとの「寄与している線の数」を持ち、
/// 変わった線の分だけ足し引きして、盤全体の領域を更新する。結果は zone_of と同じ集合。
pub struct ZoneCache {
    /// [攻め側の色][線] → その線の寄与マスク
    e: Box<[[u16; crate::geom::NUM_LINES]; 2]>,
    /// [攻め側の色][点] → 寄与している線の数
    cnt: Box<[[u8; crate::geom::CELLS]; 2]>,
    z: [Zone; 2],
    last_id: [u64; 2],
    last_touches: [u64; 2],
}

impl Default for ZoneCache {
    fn default() -> Self {
        ZoneCache {
            e: Box::new([[0; crate::geom::NUM_LINES]; 2]),
            cnt: Box::new([[0; crate::geom::CELLS]; 2]),
            z: [[0; 4]; 2],
            last_id: [0; 2],
            last_touches: [0; 2],
        }
    }
}

impl ZoneCache {
    #[inline]
    fn update_line(&mut self, b: &Board, att: Color, ci: usize, l: usize) {
        let m = b.line_zone_mask(l, att);
        let old = self.e[ci][l];
        if old == m {
            return;
        }
        self.e[ci][l] = m;
        let g = crate::geom::geom();
        let (mut gone, mut came) = (old & !m, m & !old);
        while gone != 0 {
            let i = gone.trailing_zeros() as usize;
            gone &= gone - 1;
            let q = g.line_cells[l][i] as usize;
            self.cnt[ci][q] -= 1;
            if self.cnt[ci][q] == 0 {
                self.z[ci][q >> 6] &= !(1 << (q & 63));
            }
        }
        while came != 0 {
            let i = came.trailing_zeros() as usize;
            came &= came - 1;
            let q = g.line_cells[l][i] as usize;
            if self.cnt[ci][q] == 0 {
                self.z[ci][q >> 6] |= 1 << (q & 63);
            }
            self.cnt[ci][q] += 1;
        }
    }

    pub fn zone(&mut self, b: &Board, att: Color) -> Zone {
        let ci = att.idx();
        let id = b.id();
        if self.last_id[ci] == id {
            if let Some(mut dirty) = b.touched_lines_since(self.last_touches[ci]) {
                while dirty != 0 {
                    let l = dirty.trailing_zeros() as usize;
                    dirty &= dirty - 1;
                    self.update_line(b, att, ci, l);
                }
                self.last_touches[ci] = b.line_touches();
                return self.z[ci];
            }
        }
        for l in 0..crate::geom::NUM_LINES {
            self.update_line(b, att, ci, l);
        }
        self.last_id[ci] = id;
        self.last_touches[ci] = b.line_touches();
        self.z[ci]
    }
}

/// 盤全体の色 c の五の点。
pub fn five_points_all(b: &Board, c: Color) -> Vec<usize> {
    bits_iter(b.five_bits(c)).collect()
}

/// VCF探索器。置換表(VCFなしと読み切った局面)と禁手キャッシュを呼び出し間で共有する。
/// 盤に置く前に不詰表を引くか(VCT_NOPREPROBE で無効, 比較用。起動時に1回だけ読む)
fn preprobe_enabled() -> bool {
    static E: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *E.get_or_init(|| std::env::var_os("VCT_NOPREPROBE").is_none())
}

#[derive(Default)]
pub struct Vcf {
    /// 完全に読み切って VCF なしと分かった局面(攻め側の手番, key = 局面+攻め側)。
    no_vcf: NoVcfTable,
    /// 直前の search が NotFound(完全)だったときの関連領域
    pub last_zone: Option<Zone>,
    pub forbidden: ForbiddenCache,
    pub nodes: u64,
    extra: Option<usize>,
    pub extra_hits: u64,
    /// 取り除いて考えてよい石(色つき)。各節点で、これらの石を除いた局面が不詰と記録済みで、
    /// どの石もその関連領域の外なら、探索せずに不詰とする(tests/zone_transfer.rs で健全性を確認)。
    /// 盤上にある石だけを入れること。呼び出し側が設定し、使い終わったら空にする。
    pub shift: Vec<(usize, Color)>,
    pub shift_hits: u64,
    /// 盤に置く前に不詰表を引いて当たった回数
    pub preprobe_hits: u64,
    zcache: ZoneCache,
    /// 候補リストの使い回し(割り当てを減らす)
    pool: Vec<Vec<usize>>,
    scored: Vec<(i32, usize)>,
    /// 結果ごとの [呼び出し回数, ノード数]: Found, NotFound, Unknown
    pub tally: [[u64; 2]; 3],
    budget_left: u64,
    aborted: bool,
    limits: Option<(std::time::Instant, std::sync::Arc<std::sync::atomic::AtomicBool>)>,
    observer: Option<crate::dfpn::SearchObserver>,
    observer_root: usize,
    observer_attacker: Option<Color>,
    observer_last: Option<std::time::Instant>,
}

impl Vcf {
    pub(crate) fn set_limits(&mut self, deadline: std::time::Instant, cancel: std::sync::Arc<std::sync::atomic::AtomicBool>) {
        self.limits = Some((deadline, cancel));
    }

    pub(crate) fn set_observer(
        &mut self,
        observer: Option<crate::dfpn::SearchObserver>,
        root: usize,
        attacker: Color,
    ) {
        self.observer = observer;
        self.observer_root = root;
        self.observer_attacker = Some(attacker);
        self.observer_last = None;
    }

    pub(crate) fn observe(&mut self, b: &Board) {
        let Some(observer) = &self.observer else { return };
        if b.history().len() <= self.observer_root
            || self.observer_last.is_some_and(|last| last.elapsed() < std::time::Duration::from_millis(33))
        {
            return;
        }
        let Some(attacker) = self.observer_attacker else { return };
        let moves = &b.history()[self.observer_root..];
        if moves.iter().enumerate().any(|(i, &p)| {
            let color = if i % 2 == 0 { attacker } else { attacker.opp() };
            b.get(p as usize) != crate::board::cell_of(color)
        }) {
            return;
        }
        self.observer_last = Some(std::time::Instant::now());
        (observer.0)(moves.iter().map(|&p| (p, b.get(p as usize))).collect());
    }
    pub fn new() -> Self {
        Self::default()
    }

    /// 不詰表の大きさ(2^log2 項目)を指定して作る。探索器は大きな表を使う。
    pub fn with_table(log2: u8) -> Self {
        Vcf {
            no_vcf: NoVcfTable::new(log2),
            ..Self::default()
        }
    }

    #[inline]
    fn key(b: &Board, attacker: Color) -> u64 {
        b.key(attacker)
    }

    /// 黒が p に打てるか(禁手でない)。白は常に可。
    #[inline]
    fn legal(&mut self, b: &Board, p: usize, c: Color) -> bool {
        c == Color::White || !self.forbidden.is_forbidden(b, p)
    }

    /// 攻め側 attacker の手番で VCF を探す。盤は呼び出し前の状態に戻る。
    pub fn search(&mut self, b: &mut Board, attacker: Color, budget: u64) -> VcfResult {
        self.search_extra(b, attacker, budget, None)
    }

    /// Share the no-four result with subsequent threat classifications. This
    /// fast path returns before attack() has a chance to store its zone.
    pub(crate) fn remember_no_four(&mut self, b: &Board, att: Color, zone: Zone) {
        if !b.has_four_point(att) && !b.has_five_point(att.opp()) {
            self.no_vcf.insert(Self::key(b, att), zone);
        }
    }

    /// `extra` = 直前に置いた攻め側の石(脅しの分類用)。各節点で「その石が無い局面」が
    /// VCF不詰として置換表にあり、かつ石が関連領域の外なら、探索せずに不詰とする。
    pub fn search_extra(
        &mut self,
        b: &mut Board,
        attacker: Color,
        budget: u64,
        extra: Option<usize>,
    ) -> VcfResult {
        self.extra = extra;
        self.budget_left = budget;
        self.aborted = false;
        self.last_zone = None;
        let def = attacker.opp();
        // 攻め側に五の点があれば即勝ち
        if let Some(p) = bits_iter(b.five_bits(attacker)).next() {
            return VcfResult::Found(VcfLine {
                moves: vec![],
                finish: Finish::Five(p),
            });
        }
        let dfives = five_points_all(b, def);
        if dfives.is_empty() && !b.has_four_point(attacker) {
            // last_zone を読むのは脅しの分類(extra あり)でない探索の直後だけ
            if extra.is_none() {
                self.last_zone = Some(self.zcache.zone(b, attacker));
            }
            return VcfResult::NotFound; // 四を打てる点がない
        }
        let mut path = Vec::new();
        let mut finish = None;
        let n0 = self.nodes;
        let mut zone = [0u64; 4];
        let ok = self.attack(b, attacker, &dfives, &mut path, &mut finish, &mut zone);
        if !ok && !self.aborted {
            self.last_zone = Some(zone);
        }
        let cat = if self.aborted {
            2
        } else if ok {
            0
        } else {
            1
        };
        self.tally[cat][0] += 1;
        self.tally[cat][1] += self.nodes - n0;
        if self.aborted {
            VcfResult::Unknown
        } else if ok {
            path.reverse();
            VcfResult::Found(VcfLine {
                moves: path,
                finish: finish.expect("finish set on success"),
            })
        } else {
            VcfResult::NotFound
        }
    }

    /// 攻め側の手番。不変条件: 攻め側に五の点はない。`dfives` = 防御側の五の点。
    /// 成功時は path に手を逆順で積み、finish を設定する。
    fn attack(
        &mut self,
        b: &mut Board,
        att: Color,
        dfives: &[usize],
        path: &mut Vec<usize>,
        finish: &mut Option<Finish>,
        zone: &mut Zone,
    ) -> bool {
        if self.nodes & 63 == 0 {
            if self.limits.as_ref().is_some_and(|(deadline, cancel)| {
                std::time::Instant::now() >= *deadline || cancel.load(std::sync::atomic::Ordering::Relaxed)
            }) {
                self.aborted = true;
                return false;
            }
            self.observe(b);
        }
        if self.budget_left == 0 {
            self.aborted = true;
            return false;
        }
        self.budget_left -= 1;
        self.nodes += 1;
        let key = Self::key(b, att);
        if let Some(z) = self.no_vcf.get(key) {
            or_zone(zone, &z);
            return false;
        }
        if let Some(m) = self.extra {
            let key0 = key ^ Board::zobrist_stone(att, m);
            if let Some(z0) = self.no_vcf.get(key0) {
                if !zone_contains(&z0, m) {
                    // m の無い局面と同じ探索木になる。m の線上 ±4 を加えた領域で記録する
                    let mut z = z0;
                    or_zone(&mut z, &crate::geom::geom().near4[m]);
                    or_zone(zone, &z);
                    self.no_vcf.insert(key, z);
                    self.extra_hits += 1;
                    return false;
                }
            }
        }

        if !self.shift.is_empty() {
            let mut ks = key;
            for &(p, c) in &self.shift {
                ks ^= Board::zobrist_stone(c, p);
            }
            // shift の石を除いた局面、さらに extra も除いた局面
            let variants = [(ks, None), (0, self.extra)];
            for (i, &(k0, also)) in variants.iter().enumerate() {
                let k0 = if i == 1 {
                    match also {
                        Some(m) => ks ^ Board::zobrist_stone(att, m),
                        None => continue,
                    }
                } else {
                    k0
                };
                let Some(z0) = self.no_vcf.get(k0) else {
                    continue;
                };
                let outside = self.shift.iter().all(|&(p, _)| !zone_contains(&z0, p))
                    && also.is_none_or(|m| !zone_contains(&z0, m));
                if outside {
                    let mut z = z0;
                    for &(p, _) in &self.shift {
                        or_zone(&mut z, lines5(p));
                    }
                    if let Some(m) = also {
                        or_zone(&mut z, lines5(m));
                    }
                    or_zone(zone, &z);
                    self.no_vcf.insert(key, z);
                    self.shift_hits += 1;
                    return false;
                }
            }
        }

        // この節点の関連領域(子の領域と、禁手で打てなかった四の点の周り)
        let mut z = [0u64; 4];
        let cands: Vec<usize> = match dfives.len() {
            0 => {
                let mut v = self.pool.pop().unwrap_or_default();
                v.clear();
                self.four_moves(b, att, &mut v, &mut z);
                v
            }
            1 => {
                // 防御側の四を止める手しか打てない。それ自体が四である必要がある
                let p = dfives[0];
                let mut v = self.pool.pop().unwrap_or_default();
                v.clear();
                if flags4(b, p, att).iter().any(|&f| f & FOUR != 0) {
                    if self.legal(b, p, att) {
                        v.push(p);
                    } else {
                        or_zone(&mut z, lines5(p));
                    }
                }
                v
            }
            _ => {
                let mut v = self.pool.pop().unwrap_or_default();
                v.clear();
                v
            }
        };

        let def = att.opp();
        // 節点ごとの一時リストは使い回す(毎回の確保・解放が数%かかっていた)
        let mut stops: Vec<usize> = self.pool.pop().unwrap_or_default();
        stops.clear();
        let mut new_dfives: Vec<usize> = self.pool.pop().unwrap_or_default();
        new_dfives.clear();
        let mut result = false;
        for &m in cands.iter() {
            // 盤に置く前に、四 m と止め s の後の局面が不詰表にあるかを引く(あれば置かずに次へ)。
            // 結果・節点数・予算の使い方は、置いてから子の attack で表に当たる場合と同じ。
            // 防御側が白のときだけ(黒なら止め点の禁手を確かめるために盤が要る)。
            // 防御側の五の点は m の前に無いか m 自身なので、m の後の止め点が防御側の五になることはない
            if def == Color::White && preprobe_enabled() {
                let f = flags4(b, m, att);
                let mut dirs = 0u8;
                for (d, &x) in f.iter().enumerate() {
                    if x & FOUR != 0 {
                        dirs |= 1 << d;
                    }
                }
                stops.clear();
                b.five_points_if(m, att, dirs, &mut stops);
                if stops.len() == 1 {
                    let s = stops[0];
                    let k = Self::key(b, att) ^ Board::zobrist_stone(att, m) ^ Board::zobrist_stone(def, s);
                    if let Some(zz) = self.no_vcf.get(k) {
                        if self.budget_left == 0 {
                            self.aborted = true;
                            break;
                        }
                        self.budget_left -= 1;
                        self.nodes += 1;
                        self.preprobe_hits += 1;
                        or_zone(&mut z, &zz);
                        continue;
                    }
                }
            }
            b.play(m, att);
            stops.clear();
            five_points_near(b, m, att, &mut stops);
            let mut won = false;
            if stops.len() >= 2 {
                *finish = Some(Finish::DoubleFour(stops.clone()));
                won = true;
            } else if let Some(&s) = stops.first() {
                if makes_five(b, s, def) {
                    // 止める手が防御側の五 → この四は不成立
                } else if def == Color::Black && self.forbidden.is_forbidden(b, s) {
                    *finish = Some(Finish::ForbiddenStop(s));
                    won = true;
                } else {
                    if def == Color::Black {
                        // 白の石が黒の止め点の禁手性を変えうる範囲
                        or_zone(&mut z, lines5(s));
                    }
                    b.play(s, def);
                    new_dfives.clear();
                    five_points_near(b, s, def, &mut new_dfives);
                    if self.attack(b, att, &new_dfives, path, finish, &mut z) {
                        path.push(s);
                        won = true;
                    }
                    b.undo();
                }
            }
            b.undo();
            if won {
                path.push(m);
                result = true;
                break;
            }
            if self.aborted {
                break;
            }
        }
        let mut cands = cands;
        cands.clear();
        self.pool.push(cands);
        // 使い回すリストは必ず空にして戻す(候補リストとしても取り出されるため)
        stops.clear();
        new_dfives.clear();
        self.pool.push(stops);
        self.pool.push(new_dfives);
        if result || self.aborted {
            return result;
        }
        or_zone(&mut z, &self.zcache.zone(b, att));
        or_zone(zone, &z);
        self.no_vcf.insert(key, z);
        false
    }

    /// 既知の VCF 手順 line が局面 b でもそのまま成立するか(探索せずに再生だけで確かめる)。
    /// attack() と同じ規則で、各攻め手を line の手に固定して辿る。
    pub fn follow_line(&mut self, b: &mut Board, att: Color, line: &VcfLine) -> bool {
        self.follow_line_trace(b, att, line).is_some()
    }

    /// follow_line と同じ判定をし、通った場合は実際に通った手順(途中で五が打てるなら
    /// そこまでの手 + 五、四の止め点が2つ以上ならそこまで)を返す。
    pub fn follow_line_trace(
        &mut self,
        b: &mut Board,
        att: Color,
        line: &VcfLine,
    ) -> Option<VcfLine> {
        let def = att.opp();
        let mut played = 0;
        let mut result = None;
        let mut stops = Vec::with_capacity(4);
        let mut i = 0;
        loop {
            if let Some(p) = bits_iter(b.five_bits(att)).next() {
                result = Some(VcfLine {
                    moves: line.moves[..i].to_vec(),
                    finish: Finish::Five(p),
                });
                break;
            }
            if i >= line.moves.len() {
                break;
            }
            let m = line.moves[i];
            // 防御側の五の点(数と、1つならその点。毎回 Vec を作らない)
            let dbits = b.five_bits(def);
            let dcount: u32 = dbits.iter().map(|w| w.count_ones()).sum();
            if !b.is_empty(m)
                || dcount >= 2
                || (dcount == 1 && bits_iter(dbits).next() != Some(m))
                || !flags4(b, m, att).iter().any(|&f| f & FOUR != 0)
                || !self.legal(b, m, att)
            {
                break;
            }
            b.play(m, att);
            played += 1;
            stops.clear();
            five_points_near(b, m, att, &mut stops);
            if stops.len() >= 2 {
                result = Some(VcfLine {
                    moves: line.moves[..=i].to_vec(),
                    finish: Finish::DoubleFour(stops.clone()),
                });
                break;
            }
            let Some(&s) = stops.first() else { break };
            if makes_five(b, s, def) {
                break;
            }
            if def == Color::Black && self.forbidden.is_forbidden(b, s) {
                result = Some(VcfLine {
                    moves: line.moves[..=i].to_vec(),
                    finish: Finish::ForbiddenStop(s),
                });
                break;
            }
            if i + 1 >= line.moves.len() || line.moves[i + 1] != s {
                // 記録と違う止め点(手順がずれた)
                b.play(s, def);
                played += 1;
                let mut l = line.moves[..=i].to_vec();
                l.push(s);
                // 以降は記録の手順を続けられないので打ち切り
                let _ = l;
                break;
            }
            b.play(s, def);
            played += 1;
            i += 2;
        }
        for _ in 0..played {
            b.undo();
        }
        result
    }

    /// 攻め側が打てる四の手を、有望な順に並べて返す。
    /// 攻め側の四の手を有望な順に out へ。禁手で打てない四の点は、その線上 ±5 を zone に加える
    /// (周りの石で禁手でなくなると、その点が使えるようになって VCF が生まれうるため)。
    fn four_moves(&mut self, b: &Board, att: Color, out: &mut Vec<usize>, zone: &mut Zone) {
        let last = b.history().iter().rev().copied().find(|&p| {
            let v = b.get(p as usize);
            v == crate::board::cell_of(att)
        });
        let mut scored = std::mem::take(&mut self.scored);
        scored.clear();
        for p in bits_iter(b.four_bits(att)) {
            let f = flags4(b, p, att);
            let fours = f.iter().filter(|&&x| x & FOUR != 0).count() as i32;
            if !self.legal(b, p, att) {
                or_zone(zone, lines5(p));
                continue;
            }
            let threes = f
                .iter()
                .filter(|&&x| x & THREE != 0 && x & FOUR == 0)
                .count() as i32;
            let mut score = fours * 100 + threes * 40;
            if let Some(l) = last {
                let (lx, ly) = xy(l as usize);
                let (x, y) = xy(p);
                score -= (lx - x).abs().max((ly - y).abs());
            }
            scored.push((score, p));
        }
        scored.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        out.clear();
        out.extend(scored.iter().map(|&(_, p)| p));
        self.scored = scored;
    }

    /// 攻め側の手数(`VcfLine::attacker_moves`)が最も少ない VCF を探す(最短化モード用)。
    /// 手数 1, 2, … と増やす反復深化で、`max_moves` 手まで探す。置換表(不詰表)は使わない
    /// (手数上限つきの不詰は上限ごとに違うため)。代わりに手数上限ごとの失敗表を持つ。
    /// ノード予算を超えたら `Unknown`(それまでに見つけた最短ではない可能性がある)。
    pub fn shortest(
        &mut self,
        b: &mut Board,
        attacker: Color,
        budget: u64,
        max_moves: usize,
    ) -> VcfResult {
        if let Some(p) = five_points_all(b, attacker).into_iter().next() {
            return VcfResult::Found(VcfLine {
                moves: vec![],
                finish: Finish::Five(p),
            });
        }
        let dfives = five_points_all(b, attacker.opp());
        if dfives.is_empty() && !b.has_four_point(attacker) {
            return VcfResult::NotFound;
        }
        self.budget_left = budget;
        self.aborted = false;
        let mut fail: crate::fasthash::FastMap<u64, u8> = Default::default();
        for k in 1..=max_moves {
            let mut path = Vec::new();
            let mut finish = None;
            if self.attack_k(
                b,
                attacker,
                &dfives,
                k as u32,
                &mut path,
                &mut finish,
                &mut fail,
            ) {
                path.reverse();
                return VcfResult::Found(VcfLine {
                    moves: path,
                    finish: finish.expect("finish set on success"),
                });
            }
            if self.aborted {
                return VcfResult::Unknown;
            }
        }
        VcfResult::NotFound
    }

    /// attack() と同じ規則で、攻め側の四をあと `left` 手までに限る探索(不詰表は使わない)。
    #[allow(clippy::too_many_arguments)]
    fn attack_k(
        &mut self,
        b: &mut Board,
        att: Color,
        dfives: &[usize],
        left: u32,
        path: &mut Vec<usize>,
        finish: &mut Option<Finish>,
        fail: &mut crate::fasthash::FastMap<u64, u8>,
    ) -> bool {
        if self.budget_left == 0 {
            self.aborted = true;
            return false;
        }
        self.budget_left -= 1;
        self.nodes += 1;
        let key = Self::key(b, att);
        if fail.get(&key).is_some_and(|&l| l as u32 >= left) {
            return false;
        }
        let mut z = [0u64; 4];
        let mut cands: Vec<usize> = Vec::new();
        match dfives.len() {
            0 => self.four_moves(b, att, &mut cands, &mut z),
            1 => {
                let p = dfives[0];
                if flags4(b, p, att).iter().any(|&f| f & FOUR != 0) && self.legal(b, p, att) {
                    cands.push(p);
                }
            }
            _ => {}
        }
        let def = att.opp();
        let mut stops: Vec<usize> = Vec::new();
        let mut new_dfives: Vec<usize> = Vec::new();
        for &m in cands.iter() {
            stops.clear();
            four_stops(b, m, att, &mut stops);
            // attack() と同じく、置く前に失敗表を引く(節点数と予算の数え方も、置いてから当たる場合と同じ)
            if def == Color::White && left >= 2 && stops.len() == 1 {
                let child = key ^ Board::zobrist_stone(att, m) ^ Board::zobrist_stone(def, stops[0]);
                if fail.get(&child).is_some_and(|&l| l as u32 >= left - 1) {
                    if self.budget_left == 0 {
                        self.aborted = true;
                        return false;
                    }
                    self.budget_left -= 1;
                    self.nodes += 1;
                    continue;
                }
            }
            b.play(m, att);
            let mut won = false;
            if stops.len() >= 2 {
                *finish = Some(Finish::DoubleFour(stops.clone()));
                won = true;
            } else if let Some(&s) = stops.first() {
                if makes_five(b, s, def) {
                    // 止める手が防御側の五 → 不成立
                } else if def == Color::Black && self.forbidden.is_forbidden(b, s) {
                    *finish = Some(Finish::ForbiddenStop(s));
                    won = true;
                } else if left >= 2 {
                    b.play(s, def);
                    new_dfives.clear();
                    five_points_near(b, s, def, &mut new_dfives);
                    let nd = new_dfives.clone();
                    if self.attack_k(b, att, &nd, left - 1, path, finish, fail) {
                        path.push(s);
                        won = true;
                    }
                    b.undo();
                }
            }
            b.undo();
            if won {
                path.push(m);
                return true;
            }
            if self.aborted {
                return false;
            }
        }
        fail.insert(key, left.min(255) as u8);
        false
    }

    /// 置換表のサイズ(統計用)。
    pub fn tt_len(&self) -> usize {
        self.no_vcf.len
    }
}

#[cfg(test)]
#[test]
fn observer_reports_actual_vcf_positions() {
    use std::sync::{Arc, Mutex};
    let observed = Arc::new(Mutex::new(Vec::new()));
    let target = observed.clone();
    let mut vcf = Vcf::new();
    let mut board = Board::new();
    board.play(100, Color::Black);
    board.play(101, Color::White);
    vcf.set_observer(
        Some(crate::dfpn::SearchObserver(Arc::new(move |line| {
            target.lock().unwrap().push(line);
        }))),
        1,
        Color::White,
    );
    let mut path = Vec::new();
    let mut finish = None;
    let mut zone = [0; 4];
    vcf.budget_left = 1;
    vcf.attack(&mut board, Color::White, &[], &mut path, &mut finish, &mut zone);
    assert_eq!(*observed.lock().unwrap(), vec![vec![(101, 2)]]);
}
