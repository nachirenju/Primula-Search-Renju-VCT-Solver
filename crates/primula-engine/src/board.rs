//! 探索用の高速盤面: 線ビット列 + Zobrist。play/undo は着手点を通る4本の線だけ更新する。
//!
//! ルール判定(禁手など)はここで定義しない。正は renju-core(§1.1)。

#![allow(clippy::needless_range_loop)]

use crate::geom::{geom, CELLS, NO_LINE, NUM_LINES};
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

static NEXT_BOARD_ID: AtomicU64 = AtomicU64::new(1);

fn next_board_id() -> u64 {
    NEXT_BOARD_ID.fetch_add(1, Ordering::Relaxed)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Color {
    Black = 0,
    White = 1,
}

impl From<renju_core::Stone> for Color {
    fn from(s: renju_core::Stone) -> Self {
        match s {
            renju_core::Stone::Black => Color::Black,
            renju_core::Stone::White => Color::White,
        }
    }
}
impl From<Color> for renju_core::Stone {
    fn from(c: Color) -> Self {
        match c {
            Color::Black => renju_core::Stone::Black,
            Color::White => renju_core::Stone::White,
        }
    }
}

impl Color {
    #[inline]
    pub fn opp(self) -> Color {
        match self {
            Color::Black => Color::White,
            Color::White => Color::Black,
        }
    }
    #[inline]
    pub fn idx(self) -> usize {
        self as usize
    }
}

/// セルの値: 0=空, 1=黒, 2=白
pub const EMPTY: u8 = 0;

#[inline]
pub fn cell_of(c: Color) -> u8 {
    c as u8 + 1
}

struct Zobrist {
    stone: [[u64; CELLS]; 2],
    side: u64,
}

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn zobrist() -> &'static Zobrist {
    static Z: OnceLock<Zobrist> = OnceLock::new();
    Z.get_or_init(|| {
        let mut s = 0x5643_5453_4F4C_5645u64; // 固定シード
        let mut z = Zobrist {
            stone: [[0; CELLS]; 2],
            side: 0,
        };
        for c in 0..2 {
            for p in 0..CELLS {
                z.stone[c][p] = splitmix64(&mut s);
            }
        }
        z.side = splitmix64(&mut s);
        z
    })
}

pub struct Board {
    /// ZoneCache 用の個体ID(clone 時は別IDを採番し、別盤面との取り違えを防ぐ)
    id: u64,
    /// 直近に変更された線IDのリングバッファ(ZoneCache が72本全走査を省くため)
    touched_lines: [u8; 64],
    line_touches: u64,
    cells: [u8; CELLS],
    /// lines[line][color] のビット i = 線上の位置 i に石がある
    lines: [[u16; 2]; NUM_LINES],
    hash: u64,
    history: Vec<u8>,
    /// 線ごとのパターン(空点のフラグと点のマスク, §3.3)。線の石の並びだけで決まる。
    info: Box<[LineInfo; NUM_LINES]>,
    /// info の四・五のマスクの写し([0]=四, [1]=五)[色][線]。問い合わせ時に線をまたいで和を取る。
    lmask: [[[u16; NUM_LINES]; 2]; 2],
    /// undo 用: 手ごとの、着手点を通る4本の線の旧パターン
    saved: Vec<[LineInfo; 4]>,
}

/// 線1本のパターン。線の長さと黒白の石の並びだけの関数なので、計算結果をメモから写して使える。
#[derive(Clone, Copy, Default)]
struct LineInfo {
    /// メモの照合用: 黒のビット列(線の長さの位置に番兵) | 白のビット列 << 16。0 は未使用
    key: u32,
    /// [色] 置くと四になる空点
    four: [u16; 2],
    /// [色] 置くと五になる空点
    five: [u16; 2],
    /// [色] 置くと三になる空点
    three: [u16; 2],
    /// [攻め側の色] VCF の関連領域への寄与(vcf::line_zone)
    zone: [u16; 2],
    /// [色][線上の位置] のフラグ(石のある点と線の外は 0。位置15は常に 0 で「線なし」に使う)
    flags: [[u8; 16]; 2],
}

const MEMO_BITS: u32 = 13;
thread_local! {
    /// 線の状態 → パターンのメモ(直接写像, 衝突したら上書き)。
    static LINE_MEMO: Box<[Cell<LineInfo>]> =
        vec![Cell::new(LineInfo::default()); 1 << MEMO_BITS].into_boxed_slice();
}

/// 線1本のパターンを窓パターン表から計算する。
fn compute_line(bb: u16, wb: u16, len: u32, key: u32) -> LineInfo {
    let t = crate::pattern::tables();
    let (tb, tw, p3): (&[u8], &[u8], &[u32; 2048]) = (&t.t[0][..], &t.t[1][..], &t.p3);
    let mut r = LineInfo { key, ..Default::default() };
    let wall = u32::MAX << len;
    let (bb32, wb32) = (bb as u32, wb as u32);
    let own = [bb32 << 5, wb32 << 5];
    let blk = [((wb32 | wall) << 5) | 0x1F, ((bb32 | wall) << 5) | 0x1F];
    // 線上の自石が1個以下の色は、どの空点のフラグも 0
    // (pattern の table_properties_used_by_board で全キーを確認済み)
    let few = [bb.count_ones() <= 1, wb.count_ones() <= 1];
    for (c, tab) in [tb, tw].into_iter().enumerate() {
        if few[c] {
            continue;
        }
        for i in 0..len {
            if (bb | wb) & (1 << i) != 0 {
                continue;
            }
            let k = crate::pattern::key3(p3, (own[c] >> i) & 0x7FF, (blk[c] >> i) & 0x7FF);
            let x = tab[k as usize];
            r.flags[c][i as usize] = x;
            r.four[c] |= u16::from(x & crate::pattern::FOUR != 0) << i;
            r.five[c] |= u16::from(x & crate::pattern::FIVE != 0) << i;
            r.three[c] |= u16::from(x & crate::pattern::THREE != 0) << i;
        }
    }
    r.zone = [
        crate::vcf::line_zone(bb, wb, len),
        crate::vcf::line_zone(wb, bb, len),
    ];
    r
}

#[inline]
fn line_info(memo: &[Cell<LineInfo>], bb: u16, wb: u16, len: u32) -> LineInfo {
    let key = bb as u32 | (1 << len) | ((wb as u32) << 16);
    let slot = &memo[(key.wrapping_mul(0x9E37_79B1) >> (32 - MEMO_BITS)) as usize];
    let hit = slot.get();
    if hit.key == key {
        return hit;
    }
    let r = compute_line(bb, wb, len, key);
    slot.set(r);
    r
}

impl Clone for Board {
    fn clone(&self) -> Self {
        Board {
            id: next_board_id(),
            touched_lines: [0; 64],
            line_touches: 0,
            cells: self.cells,
            lines: self.lines,
            hash: self.hash,
            history: self.history.clone(),
            info: self.info.clone(),
            lmask: self.lmask,
            saved: self.saved.clone(),
        }
    }
}

/// 225bit 集合の要素を昇順に列挙する。
pub fn bits_iter(bits: [u64; 4]) -> impl Iterator<Item = usize> {
    (0..4).flat_map(move |w| {
        let mut x = bits[w];
        std::iter::from_fn(move || {
            if x == 0 {
                None
            } else {
                let t = x.trailing_zeros() as usize;
                x &= x - 1;
                Some(w * 64 + t)
            }
        })
    })
}

impl Default for Board {
    fn default() -> Self {
        Self::new()
    }
}

impl Board {
    pub fn new() -> Self {
        let g = geom();
        Board {
            id: next_board_id(),
            touched_lines: [0; 64],
            line_touches: 0,
            cells: [EMPTY; CELLS],
            lines: [[0; 2]; NUM_LINES],
            hash: 0,
            history: Vec::with_capacity(CELLS),
            info: Box::new(std::array::from_fn(|l| {
                let len = g.line_len[l] as u32;
                compute_line(0, 0, len, 1 << len)
            })),
            lmask: [[[0; NUM_LINES]; 2]; 2],
            saved: Vec::with_capacity(64),
        }
    }

    /// p を通る4本の線のパターンを保存しつつ、今の石の並びのものに置き換える。
    fn save_and_refresh_around(&mut self, p: usize) {
        let g = geom();
        let mut old = [LineInfo::default(); 4];
        LINE_MEMO.with(|memo| {
            for d in 0..4 {
                let l = g.line_of[p][d].0;
                if l == NO_LINE {
                    continue;
                }
                let l = l as usize;
                let [bb, wb] = self.lines[l];
                old[d] = self.info[l];
                let new = line_info(memo, bb, wb, g.line_len[l] as u32);
                self.set_line(l, &new);
            }
        });
        self.saved.push(old);
    }

    #[inline]
    fn set_line(&mut self, l: usize, x: &LineInfo) {
        self.info[l] = *x;
        for c in 0..2 {
            self.lmask[0][c][l] = x.four[c];
            self.lmask[1][c][l] = x.five[c];
        }
    }

    /// 線 l の [四, 三] の点のマスク(色 c が置くと四・三になる空点)。
    #[inline]
    pub(crate) fn line_four_three(&self, l: usize, c: Color) -> [u16; 2] {
        let x = &self.info[l];
        [x.four[c.idx()], x.three[c.idx()]]
    }

    /// 線 l の、攻め側 att の VCF の関連領域への寄与(vcf::zone_of の線1本分)。
    #[inline]
    pub(crate) fn line_zone_mask(&self, l: usize, att: Color) -> u16 {
        self.info[l].zone[att.idx()]
    }

    /// lmask[kind][c] のどれかの線が 0 でないか(分岐なしの OR 畳み込み。ベクトル化される)。
    #[inline]
    fn any_mask(&self, kind: usize, c: Color) -> bool {
        self.lmask[kind][c.idx()].iter().fold(0u16, |a, &x| a | x) != 0
    }

    fn union_bits(&self, kind: usize, c: Color) -> [u64; 4] {
        let g = geom();
        let mut out = [0u64; 4];
        // 線4本ずつまとめて 0 を読み飛ばす(四・五の点がある線はふつう数本しかない)
        const _: () = assert!(NUM_LINES % 4 == 0, "chunks_exact(4) で線を取りこぼさない");
        for (ci, chunk) in self.lmask[kind][c.idx()].chunks_exact(4).enumerate() {
            if (chunk[0] | chunk[1] | chunk[2] | chunk[3]) == 0 {
                continue;
            }
            for (j, &mk) in chunk.iter().enumerate() {
                let l = ci * 4 + j;
                let mut x = mk;
                while x != 0 {
                    let i = x.trailing_zeros() as usize;
                    x &= x - 1;
                    let q = g.line_cells[l][i] as usize;
                    out[q >> 6] |= 1 << (q & 63);
                }
            }
        }
        out
    }

    /// 点 p を通る4本の線上 ±4 にある、色 c の五の点を out に加える。
    #[inline]
    pub fn five_points_near(&self, p: usize, c: Color, out: &mut Vec<usize>) {
        let g = geom();
        for d in 0..4 {
            let (l, pos) = g.line_of[p][d];
            if l == NO_LINE {
                continue;
            }
            let l = l as usize;
            let win = ((0x1FFu32 << pos) >> 4) as u16 & !(1u16 << pos);
            let mut x = self.lmask[1][c.idx()][l] & win;
            while x != 0 {
                let i = x.trailing_zeros() as usize;
                x &= x - 1;
                let q = g.line_cells[l][i] as usize;
                if !out.contains(&q) {
                    out.push(q);
                }
            }
        }
    }

    /// 空点 p に色 c を置いたと仮定したとき、p を通る方向 d(dirs のビット)の線上 ±4 にできる
    /// 色 c の五の点を out に加える(盤は変えない)。play(p, c) の後の five_points_near(p, c) を、
    /// dirs に含まれる方向に限って求めるのと同じ(順序も同じ)。
    #[inline]
    pub fn five_points_if(&self, p: usize, c: Color, dirs: u8, out: &mut Vec<usize>) {
        let g = geom();
        for d in 0..4 {
            if dirs & (1 << d) == 0 {
                continue;
            }
            let (l, pos) = g.line_of[p][d];
            if l == NO_LINE {
                continue;
            }
            let l = l as usize;
            let len = g.line_len[l] as u32;
            let [bb, wb] = self.lines[l];
            let (own, opp) = match c {
                Color::Black => (bb as u32, wb as u32),
                Color::White => (wb as u32, bb as u32),
            };
            let own = own | (1 << pos);
            let occ = own | opp;
            let lo = (pos as u32).saturating_sub(4);
            let hi = (pos as u32 + 4).min(len - 1);
            for i in lo..=hi {
                if occ & (1 << i) != 0 {
                    continue;
                }
                // 表の FIVE と同じ判定を連の長さで直接: i に置いた連が 5(黒)/ 5 以上(白)
                // (pattern の table_properties_used_by_board で全キーを確認済み)
                let x = own | (1 << i);
                let run = (!(x >> i)).trailing_zeros() + (!(x << (31 - i))).leading_zeros() - 1;
                let five = match c {
                    Color::Black => run == 5,
                    Color::White => run >= 5,
                };
                if five {
                    let q = g.line_cells[l][i as usize] as usize;
                    if !out.contains(&q) {
                        out.push(q);
                    }
                }
            }
        }
    }

    /// 点 p(石があってもよい)を空点とみなしたとき、色 c が p に置くと五になるか
    /// (p の石を取り除いた盤での five_bits(c) に p が入るかと同じ。盤は変えない)。
    pub fn five_if_vacant(&self, p: usize, c: Color) -> bool {
        let g = geom();
        let t = crate::pattern::tables();
        let (tab, p3): (&[u8], &[u32; 2048]) = (&t.t[c.idx()][..], &t.p3);
        for d in 0..4 {
            let (l, pos) = g.line_of[p][d];
            if l == NO_LINE {
                continue;
            }
            let len = g.line_len[l as usize] as u32;
            let [bb, wb] = self.lines[l as usize];
            let (own, opp) = match c {
                Color::Black => (bb as u32, wb as u32),
                Color::White => (wb as u32, bb as u32),
            };
            let vacant = !(1u32 << pos);
            let own_ext = (own & vacant) << 5;
            let blk_ext = (((opp & vacant) | (u32::MAX << len)) << 5) | 0x1F;
            let s = pos as u32;
            let k = crate::pattern::key3(p3, (own_ext >> s) & 0x7FF, (blk_ext >> s) & 0x7FF);
            if tab[k as usize] & crate::pattern::FIVE != 0 {
                return true;
            }
        }
        false
    }

    /// 色 c が置くと四(どれかの方向)になる空点。黒の禁手は含みうる。
    #[inline]
    pub fn four_bits(&self, c: Color) -> [u64; 4] {
        self.union_bits(0, c)
    }
    /// 色 c に四を打てる点があるか。
    #[inline]
    pub fn has_four_point(&self, c: Color) -> bool {
        self.any_mask(0, c)
    }
    /// 色 c が置くと五になる空点。
    #[inline]
    pub fn five_bits(&self, c: Color) -> [u64; 4] {
        self.union_bits(1, c)
    }
    #[inline]
    pub fn has_five_point(&self, c: Color) -> bool {
        self.any_mask(1, c)
    }

    /// 空点 p に色 c を置いたときの4方向のフラグ(キャッシュ)。
    #[inline]
    pub fn flags4(&self, p: usize, c: Color) -> [u8; 4] {
        let g = geom();
        let c = c.idx();
        std::array::from_fn(|d| {
            let (l, pos) = g.flag_at[p][d];
            self.info[l as usize].flags[c][(pos & 15) as usize]
        })
    }

    #[inline]
    pub fn get(&self, p: usize) -> u8 {
        self.cells[p]
    }
    #[inline]
    pub fn is_empty(&self, p: usize) -> bool {
        self.cells[p] == EMPTY
    }
    #[inline]
    pub fn stone_count(&self) -> usize {
        self.history.len()
    }
    pub fn history(&self) -> &[u8] {
        &self.history
    }
    /// 石の配置だけのハッシュ。
    #[inline]
    pub fn hash(&self) -> u64 {
        self.hash
    }
    /// 局面 + 手番のハッシュ(置換表キー, §5.5)。
    #[inline]
    pub fn key(&self, to_move: Color) -> u64 {
        match to_move {
            Color::Black => self.hash,
            Color::White => self.hash ^ zobrist().side,
        }
    }
    /// 石 (c, p) の Zobrist 値。
    #[inline]
    pub fn zobrist_stone(c: Color, p: usize) -> u64 {
        zobrist().stone[c.idx()][p]
    }

    /// p に c を置いた後の局面 + 手番 next のキー(実際には打たない)。
    #[inline]
    pub fn key_after(&self, p: usize, c: Color, next: Color) -> u64 {
        let h = self.hash ^ zobrist().stone[c.idx()][p];
        match next {
            Color::Black => h,
            Color::White => h ^ zobrist().side,
        }
    }
    #[inline]
    pub fn line_bits(&self, line: usize) -> [u16; 2] {
        self.lines[line]
    }
    #[inline]
    pub(crate) fn id(&self) -> u64 {
        self.id
    }
    #[inline]
    pub(crate) fn line_touches(&self) -> u64 {
        self.line_touches
    }
    /// 直近 `since..self.line_touches` の間に変更された線IDのビット集合(64件以内のとき Some)。
    #[inline]
    pub(crate) fn touched_lines_since(&self, since: u64) -> Option<u128> {
        let delta = self.line_touches.checked_sub(since)?;
        if delta > 64 {
            return None;
        }
        let mut mask = 0u128;
        for t in since..self.line_touches {
            mask |= 1u128 << self.touched_lines[(t & 63) as usize];
        }
        Some(mask)
    }

    pub fn play(&mut self, p: usize, c: Color) {
        debug_assert!(self.cells[p] == EMPTY, "occupied {p}");
        self.cells[p] = cell_of(c);
        let g = geom();
        let mut touches = self.line_touches;
        for &(l, pos) in &g.line_of[p] {
            if l != NO_LINE {
                self.lines[l as usize][c.idx()] |= 1 << pos;
                self.touched_lines[(touches & 63) as usize] = l;
                touches += 1;
            }
        }
        self.line_touches = touches;
        self.hash ^= zobrist().stone[c.idx()][p];
        self.history.push(p as u8);
        self.save_and_refresh_around(p);
    }

    pub fn undo(&mut self) -> usize {
        let p = self.history.pop().expect("undo on empty history") as usize;
        let c = if self.cells[p] == 1 {
            Color::Black
        } else {
            Color::White
        };
        self.cells[p] = EMPTY;
        let g = geom();
        let mut touches = self.line_touches;
        for &(l, pos) in &g.line_of[p] {
            if l != NO_LINE {
                self.lines[l as usize][c.idx()] &= !(1 << pos);
                self.touched_lines[(touches & 63) as usize] = l;
                touches += 1;
            }
        }
        self.line_touches = touches;
        self.hash ^= zobrist().stone[c.idx()][p];
        let old = self.saved.pop().expect("saved state");
        for d in 0..4 {
            let l = g.line_of[p][d].0;
            if l != NO_LINE {
                self.set_line(l as usize, &old[d]);
            }
        }
        p
    }

    /// renju-core の盤から作る(石の追加順は index 順)。
    pub fn from_core(b: &renju_core::Board) -> Self {
        let mut r = Board::new();
        for (p, &v) in b.cells().iter().enumerate() {
            match v {
                1 => r.play(p, Color::Black),
                2 => r.play(p, Color::White),
                _ => {}
            }
        }
        r
    }

    pub fn to_core(&self) -> renju_core::Board {
        renju_core::Board::try_from_cells(&self.cells).expect("cells are 0..=2")
    }

    pub fn cells(&self) -> &[u8; CELLS] {
        &self.cells
    }

    /// 点 p・方向 d の ±5 窓を、色 c から見た3進キーにする(マス i = p から i-5 の位置)。
    #[inline]
    pub fn window_key(&self, p: usize, d: usize, c: Color) -> u32 {
        let (l, pos) = geom().line_of[p][d];
        if l == NO_LINE {
            // 中心以外すべて壁
            return crate::pattern::key3(&crate::pattern::tables().p3, 0, 0x7DF);
        }
        let len = geom().line_len[l as usize] as u32;
        let [b, w] = self.lines[l as usize];
        let (own, opp) = match c {
            Color::Black => (b as u32, w as u32),
            Color::White => (w as u32, b as u32),
        };
        let own_ext = own << 5;
        let block_ext = ((opp | (u32::MAX << len)) << 5) | 0x1F;
        let s = pos as u32;
        crate::pattern::key3(
            &crate::pattern::tables().p3,
            (own_ext >> s) & 0x7FF,
            (block_ext >> s) & 0x7FF,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn play_undo_restores() {
        let mut b = Board::new();
        let empty_lines = b.lines;
        let mut rng = 12345u64;
        for _ in 0..1000 {
            let mut played = 0;
            let n = (splitmix64(&mut rng) % 120) as usize;
            for i in 0..n {
                let p = (splitmix64(&mut rng) % CELLS as u64) as usize;
                if b.is_empty(p) {
                    let was: Vec<bool> = [Color::Black, Color::White]
                        .iter()
                        .map(|&c| bits_iter(b.five_bits(c)).any(|q| q == p))
                        .collect();
                    b.play(
                        p,
                        if i % 2 == 0 {
                            Color::Black
                        } else {
                            Color::White
                        },
                    );
                    assert!(was[0] == b.five_if_vacant(p, Color::Black));
                    assert!(was[1] == b.five_if_vacant(p, Color::White));
                    played += 1;
                }
            }
            for c in [Color::Black, Color::White] {
                let fours: Vec<usize> = bits_iter(b.four_bits(c)).collect();
                let expect: Vec<usize> = (0..CELLS)
                    .filter(|&p| {
                        b.is_empty(p)
                            && b.flags4(p, c)
                                .iter()
                                .any(|&f| f & crate::pattern::FOUR != 0)
                    })
                    .collect();
                assert_eq!(fours, expect);
                assert_eq!(b.has_four_point(c), !fours.is_empty());
                let fives: Vec<usize> = bits_iter(b.five_bits(c)).collect();
                let expect5: Vec<usize> = (0..CELLS)
                    .filter(|&p| {
                        b.is_empty(p)
                            && b.flags4(p, c)
                                .iter()
                                .any(|&f| f & crate::pattern::FIVE != 0)
                    })
                    .collect();
                assert_eq!(fives, expect5);
                assert_eq!(b.has_five_point(c), !fives.is_empty());
            }
            for p in 0..CELLS {
                if b.is_empty(p) {
                    for c in [Color::Black, Color::White] {
                        assert_eq!(b.flags4(p, c), crate::pattern::flags4_uncached(&b, p, c));
                    }
                }
            }
            // five_points_if は、実際に置いてから five_points_near で求めた結果と同じ
            for p in 0..CELLS {
                if b.is_empty(p) {
                    for c in [Color::Black, Color::White] {
                        let mut want = Vec::new();
                        let mut got = Vec::new();
                        b.five_points_if(p, c, 0xF, &mut got);
                        b.play(p, c);
                        b.five_points_near(p, c, &mut want);
                        b.undo();
                        assert_eq!(got, want);
                    }
                }
            }
            for _ in 0..played {
                b.undo();
            }
            assert_eq!(b.hash(), 0);
            assert_eq!(b.lines, empty_lines);
            assert!(b.cells.iter().all(|&c| c == EMPTY));
        }
    }
}
