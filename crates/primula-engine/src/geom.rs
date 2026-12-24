//! 盤の幾何: 72本の線、点→(線,位置)表。
//!
//! 座標は renju-core と同じ index = y*15 + x(y=0 が上)。

use std::sync::OnceLock;

pub const N: usize = 15;
pub const CELLS: usize = N * N;
pub const NUM_LINES: usize = 72;
/// 長さ5未満の斜め線上にある点の「線なし」印。
pub const NO_LINE: u8 = u8::MAX;

/// 方向: 横, 縦, 右下斜め, 右上斜め。
pub const DIRS: [(i32, i32); 4] = [(1, 0), (0, 1), (1, 1), (1, -1)];

pub struct Geom {
    /// point → 方向ごとの (line_id, 線上の位置)。line_id == NO_LINE なら線なし。
    pub line_of: [[(u8, u8); 4]; CELLS],
    /// line_of と同じ。ただし線なしは (0, 15)(線の長さは15以下なので、どの線でも使わない位置)
    pub(crate) flag_at: [[(u8, u8); 4]; CELLS],
    pub line_len: [u8; NUM_LINES],
    pub line_cells: [[u8; N]; NUM_LINES],
    /// 点 p を通る4本の線上 ±4 の点(p を除く)のビット集合
    pub near4: [[u64; 4]; CELLS],
    /// 長さ5以上の線上で、点 p から距離5以内の点(p 自身も含む)。
    pub(crate) near5: [[u64; 4]; CELLS],
    pub(crate) near2: [[u64; 4]; CELLS],
    pub(crate) attack_near4: [[u64; 4]; CELLS],
}

#[inline]
pub fn idx(x: i32, y: i32) -> usize {
    (y as usize) * N + x as usize
}

#[inline]
pub fn on_board(x: i32, y: i32) -> bool {
    (0..N as i32).contains(&x) && (0..N as i32).contains(&y)
}

#[inline]
pub fn xy(p: usize) -> (i32, i32) {
    ((p % N) as i32, (p / N) as i32)
}

fn build() -> Geom {
    let mut g = Geom {
        line_of: [[(NO_LINE, 0); 4]; CELLS],
        flag_at: [[(0, 15); 4]; CELLS],
        line_len: [0; NUM_LINES],
        line_cells: [[0; N]; NUM_LINES],
        near4: [[0; 4]; CELLS],
        near5: [[0; 4]; CELLS],
        near2: [[0; 4]; CELLS],
        attack_near4: [[0; 4]; CELLS],
    };
    let mut id = 0usize;
    for (d, &(dx, dy)) in DIRS.iter().enumerate() {
        for p in 0..CELLS {
            let (x, y) = xy(p);
            if on_board(x - dx, y - dy) {
                continue; // 線の始点ではない
            }
            let mut cells = Vec::new();
            let (mut cx, mut cy) = (x, y);
            while on_board(cx, cy) {
                cells.push(idx(cx, cy));
                cx += dx;
                cy += dy;
            }
            if cells.len() < 5 {
                continue;
            }
            g.line_len[id] = cells.len() as u8;
            for (i, &c) in cells.iter().enumerate() {
                g.line_cells[id][i] = c as u8;
                g.line_of[c][d] = (id as u8, i as u8);
                g.flag_at[c][d] = (id as u8, i as u8);
                for &q in &cells[i.saturating_sub(4)..(i + 5).min(cells.len())] {
                    g.attack_near4[c][q >> 6] |= 1 << (q & 63);
                }
                let start = i.saturating_sub(5);
                let end = (i + 6).min(cells.len());
                for &q in &cells[start..end] {
                    g.near5[c][q >> 6] |= 1 << (q & 63);
                }
            }
            id += 1;
        }
    }
    assert_eq!(id, NUM_LINES);
    for p in 0..CELLS {
        let (x, y) = xy(p);
        for ny in (y - 2).max(0)..=(y + 2).min(N as i32 - 1) {
            for nx in (x - 2).max(0)..=(x + 2).min(N as i32 - 1) {
                let q = idx(nx, ny);
                g.near2[p][q >> 6] |= 1 << (q & 63);
            }
        }
        for &(dx, dy) in &DIRS {
            for k in -4..=4 {
                let (nx, ny) = (x + k * dx, y + k * dy);
                if k != 0 && on_board(nx, ny) {
                    let q = idx(nx, ny);
                    g.near4[p][q >> 6] |= 1 << (q & 63);
                }
            }
        }
    }
    g
}

pub fn geom() -> &'static Geom {
    static G: OnceLock<Geom> = OnceLock::new();
    G.get_or_init(build)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_counts() {
        let g = geom();
        let total: usize = g.line_len.iter().map(|&l| l as usize).sum();
        // 横225 + 縦225 + 斜め(長さ5以上)各 225-2*(1+2+3+4)=205
        assert_eq!(total, 225 + 225 + 205 + 205);
        for p in 0..CELLS {
            for d in 0..4 {
                let (l, pos) = g.line_of[p][d];
                if l != NO_LINE {
                    assert_eq!(g.line_cells[l as usize][pos as usize] as usize, p);
                }
            }
        }
    }
}
