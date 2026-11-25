//! 探索用の高速盤面: 線ビット列 + Zobrist。play/undo は着手点を通る4本の線だけ更新する。
//!
//! ルール判定(禁手など)はここで定義しない。正は renju-core(§1.1)。

#![allow(clippy::needless_range_loop)]

use crate::geom::{geom, CELLS, NO_LINE, NUM_LINES};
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
    /// 点ごとのパターンフラグのキャッシュ [色][点][方向](空点のみ有効, §3.3)。
    flags: Box<[[[u8; 4]; CELLS]; 2]>,
    /// 色ごとの「置くと四になる空点」「置くと五になる空点」のビット集合(§3.3)。
    /// 線ごとに持つ([0]=四, [1]=五)[色][線] の u16 マスク。問い合わせ時に線をまたいで和を取る。
    lmask: [[[u16; NUM_LINES]; 2]; 2],
    /// undo 用: 変更された空点の1方向フラグ(点, 方向, 黒, 白)と、手ごとの開始位置・4本の線のマスク・着手点自身の旧フラグ
    saved_flags: Vec<(u8, u8, u8, u8)>,
    saved_marks: Vec<(u32, [[[u16; 4]; 2]; 2], [u8; 4], [u8; 4])>,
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
            flags: self.flags.clone(),
            lmask: self.lmask,
            saved_flags: self.saved_flags.clone(),
            saved_marks: self.saved_marks.clone(),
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
        static EMPTY_FLAGS: OnceLock<Box<[[[u8; 4]; CELLS]; 2]>> = OnceLock::new();
        let flags = EMPTY_FLAGS
            .get_or_init(|| {
                let mut b = Board {
                    id: 0,
                    touched_lines: [0; 64],
                    line_touches: 0,
                    cells: [EMPTY; CELLS],
                    lines: [[0; 2]; NUM_LINES],
                    hash: 0,
                    history: Vec::new(),
                    flags: Box::new([[[0; 4]; CELLS]; 2]),
                    lmask: [[[0; NUM_LINES]; 2]; 2],
                    saved_flags: Vec::new(),
                    saved_marks: Vec::new(),
                };
                for p in 0..CELLS {
                    for d in 0..4 {
                        b.refresh(p, d);
                    }
                }
                b.flags
            })
            .clone();
        Board {
            id: next_board_id(),
            touched_lines: [0; 64],
            line_touches: 0,
            cells: [EMPTY; CELLS],
            lines: [[0; 2]; NUM_LINES],
            hash: 0,
            history: Vec::with_capacity(CELLS),
            flags,
            lmask: [[[0; NUM_LINES]; 2]; 2],
            saved_flags: Vec::with_capacity(CELLS * 48),
            saved_marks: Vec::with_capacity(CELLS),
        }
    }

    #[inline]
    fn refresh(&mut self, q: usize, d: usize) {
        if self.cells[q] != EMPTY {
            self.flags[0][q][d] = 0;
            self.flags[1][q][d] = 0;
            return;
        }
        let t = crate::pattern::tables();
        for c in [Color::Black, Color::White] {
            self.flags[c.idx()][q][d] = t.t[c.idx()][self.window_key(q, d, c) as usize];
        }
    }

    /// p を通る4本の線上 ±5 の点のフラグを保存しつつ更新する(線ビットから窓キーを直接作る)。
    fn save_and_refresh_around(&mut self, p: usize) {
        let g = geom();
        let t = crate::pattern::tables();
        // 表はスライスにしてループの外で取り出す(Vec 経由だとループのたびに読み直していた)
        let (tb, tw, p3): (&[u8], &[u8], &[u32; 2048]) = (&t.t[0][..], &t.t[1][..], &t.p3);
        let mark = self.saved_flags.len() as u32;
        let mut st = [[[0u16; 4]; 2]; 2];
        for d in 0..4 {
            let (l, pos) = g.line_of[p][d];
            if l == NO_LINE {
                continue;
            }
            let l = l as usize;
            st[0][0][d] = self.lmask[0][0][l];
            st[0][1][d] = self.lmask[0][1][l];
            st[1][0][d] = self.lmask[1][0][l];
            st[1][1][d] = self.lmask[1][1][l];
            let len = g.line_len[l] as u32;
            let [bb, wb] = self.lines[l];
            let wall = u32::MAX << len;
            let own = [(bb as u32) << 5, (wb as u32) << 5];
            let blk = [
                ((wb as u32 | wall) << 5) | 0x1F,
                ((bb as u32 | wall) << 5) | 0x1F,
            ];
            let lo = pos.saturating_sub(5) as u32;
            let hi = (pos as u32 + 5).min(len - 1);
            let seg = !(((1u32 << (hi + 1)) - 1) & !((1u32 << lo) - 1)) as u16;
            let (mut f4b, mut f4w, mut f5b, mut f5w) = (0u16, 0u16, 0u16, 0u16);
            let occ = bb | wb;
            for i in lo..=hi {
                if occ & (1 << i) != 0 {
                    continue;
                }
                let q = g.line_cells[l][i as usize] as usize;
                let kb = crate::pattern::key3(p3, (own[0] >> i) & 0x7FF, (blk[0] >> i) & 0x7FF);
                let kw = crate::pattern::key3(p3, (own[1] >> i) & 0x7FF, (blk[1] >> i) & 0x7FF);
                let (xb, xw) = (tb[kb as usize], tw[kw as usize]);
                let old_b = self.flags[0][q][d];
                let old_w = self.flags[1][q][d];
                if old_b != xb || old_w != xw {
                    self.saved_flags.push((q as u8, d as u8, old_b, old_w));
                    self.flags[0][q][d] = xb;
                    self.flags[1][q][d] = xw;
                }
                f4b |= (((xb >> 2) & 1) as u16) << i;
                f4w |= (((xw >> 2) & 1) as u16) << i;
                f5b |= ((xb & 1) as u16) << i;
                f5w |= ((xw & 1) as u16) << i;
            }
            let m = &mut self.lmask;
            m[0][0][l] = (m[0][0][l] & seg) | f4b;
            m[0][1][l] = (m[0][1][l] & seg) | f4w;
            m[1][0][l] = (m[1][0][l] & seg) | f5b;
            m[1][1][l] = (m[1][1][l] & seg) | f5w;
        }
        self.saved_marks
            .push((mark, st, self.flags[0][p], self.flags[1][p]));
        self.flags[0][p] = [0; 4];
        self.flags[1][p] = [0; 4];
    }

    fn union_bits(&self, kind: usize, c: Color) -> [u64; 4] {
        let g = geom();
        let mut out = [0u64; 4];
        for (l, &mk) in self.lmask[kind][c.idx()].iter().enumerate() {
            let mut x = mk;
            while x != 0 {
                let i = x.trailing_zeros() as usize;
                x &= x - 1;
                let q = g.line_cells[l][i] as usize;
                out[q >> 6] |= 1 << (q & 63);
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
        let t = crate::pattern::tables();
        let (tab, p3): (&[u8], &[u32; 2048]) = (&t.t[c.idx()][..], &t.p3);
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
            let own_ext = own << 5;
            let blk_ext = ((opp | (u32::MAX << len)) << 5) | 0x1F;
            let lo = (pos as u32).saturating_sub(4);
            let hi = (pos as u32 + 4).min(len - 1);
            for i in lo..=hi {
                if occ & (1 << i) != 0 {
                    continue;
                }
                let k = crate::pattern::key3(p3, (own_ext >> i) & 0x7FF, (blk_ext >> i) & 0x7FF);
                if tab[k as usize] & crate::pattern::FIVE != 0 {
                    let q = g.line_cells[l][i as usize] as usize;
                    if !out.contains(&q) {
                        out.push(q);
                    }
                }
            }
        }
    }

    /// 色 c が置くと四(どれかの方向)になる空点。黒の禁手は含みうる。
    #[inline]
    pub fn four_bits(&self, c: Color) -> [u64; 4] {
        self.union_bits(0, c)
    }
    /// 色 c に四を打てる点があるか。
    #[inline]
    pub fn has_four_point(&self, c: Color) -> bool {
        self.lmask[0][c.idx()].iter().any(|&x| x != 0)
    }
    /// 色 c が置くと五になる空点。
    #[inline]
    pub fn five_bits(&self, c: Color) -> [u64; 4] {
        self.union_bits(1, c)
    }
    #[inline]
    pub fn has_five_point(&self, c: Color) -> bool {
        self.lmask[1][c.idx()].iter().any(|&x| x != 0)
    }

    /// 空点 p に色 c を置いたときの4方向のフラグ(キャッシュ)。
    #[inline]
    pub fn flags4(&self, p: usize, c: Color) -> [u8; 4] {
        self.flags[c.idx()][p]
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
        let (mark, st, old_pb, old_pw) = self.saved_marks.pop().expect("saved state");
        self.flags[0][p] = old_pb;
        self.flags[1][p] = old_pw;
        let start = mark as usize;
        for &(q, d, fbk, fwh) in &self.saved_flags[start..] {
            self.flags[0][q as usize][d as usize] = fbk;
            self.flags[1][q as usize][d as usize] = fwh;
        }
        self.saved_flags.truncate(start);
        for d in 0..4 {
            let l = g.line_of[p][d].0;
            if l != NO_LINE {
                let l = l as usize;
                self.lmask[0][0][l] = st[0][0][d];
                self.lmask[0][1][l] = st[0][1][d];
                self.lmask[1][0][l] = st[1][0][d];
                self.lmask[1][1][l] = st[1][1][d];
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
                    b.play(
                        p,
                        if i % 2 == 0 {
                            Color::Black
                        } else {
                            Color::White
                        },
                    );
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
