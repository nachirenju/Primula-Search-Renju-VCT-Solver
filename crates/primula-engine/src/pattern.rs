//! 窓パターン表(§3.2)。点 p に色 c を置いたとき、1方向について何ができるかを引く。
//!
//! 黒ルール表(五は正確に5、6以上は長連)と白ルール表(5以上で五)の2枚。
//! 黒の三が「真の三」か(棒四完成点が禁手でないか)はここでは決めない。

#![allow(clippy::needless_range_loop)]

use crate::board::{Board, Color};
use std::sync::OnceLock;

/// pに置くと五(黒は正確に5)
pub const FIVE: u8 = 1 << 0;
/// pに置くと6以上(黒のみ立つ)
pub const OVERLINE: u8 = 1 << 1;
/// pに置くと四(pを含む五を作れる空点が1つ以上)
pub const FOUR: u8 = 1 << 2;
/// 五にできる点がこの線上に2つ以上(棒四、または一線上の四四)
pub const FOUR2: u8 = 1 << 3;
/// pに置くと棒四(pを含む連続4、両端どちらに置いても五)
pub const STRAIGHT_FOUR: u8 = 1 << 4;
/// pに置くと三(次の1手で p を含む棒四を作れる)。四と同時に立つこともある(renju-core と同じ)
pub const THREE: u8 = 1 << 5;
/// 禁手の前段フィルタ用(§3.4): p を含む5マス窓に、塞がりなしで自石が p 込み3個以上ある。
/// renju-core が三・四と数えうる方向の上位集合。
pub const MAYBE3: u8 = 1 << 6;
/// 禁手の前段フィルタ用: renju-core が「三」の候補とする窓がある
/// (p を含む5マスに自石3・空2、窓の両外側が自石でない、窓内で自石に隣接する空点がある)。
/// renju-core の三は達四点の棒四を全方向で探すので、THREE より広い。
pub const CORE3: u8 = 1 << 7;
/// 並べ替え用の補助フラグ(extra テーブルに格納。Board::play のホットパスには載せない):
/// 同方向のあと2手で、中心を含む棒四へ伸ばせる二。
pub const OPEN_TWO: u8 = 1 << 0;
/// 活三ではないが、あと1手で中心を含む四になる三。
pub const SLEEP_THREE: u8 = 1 << 1;
/// 活二ではないが、中心を含む5マス窓に塞がりなしで自石2個がある二(眠二)。
pub const CLOSED_TWO: u8 = 1 << 2;

/// 3^11: 窓11マス(0=空,1=自石,2=塞がり)の3進キー
pub const KEY3: usize = 177_147;
const W: usize = 11;
const C: usize = 5;

// 窓の各マス: 0=空, 1=自石, 2=塞がり
type Win = [u8; W];

fn run_len(a: &Win, i: usize) -> (usize, usize) {
    // a[i] が自石である前提。連の [lo, hi] を返す
    let mut lo = i;
    while lo > 0 && a[lo - 1] == 1 {
        lo -= 1;
    }
    let mut hi = i;
    while hi + 1 < W && a[hi + 1] == 1 {
        hi += 1;
    }
    (lo, hi)
}

/// 空点 i に自石を置くと、center を含む五ができるか。
fn makes_five_with_center(a: &mut Win, i: usize, exact: bool) -> bool {
    debug_assert_eq!(a[i], 0);
    a[i] = 1;
    let (lo, hi) = run_len(a, i);
    a[i] = 0;
    let len = hi - lo + 1;
    let has_center = lo <= C && C <= hi;
    has_center && if exact { len == 5 } else { len >= 5 }
}

fn five_points_with_center(a: &mut Win, exact: bool) -> usize {
    let mut n = 0;
    for i in 0..W {
        if a[i] == 0 && makes_five_with_center(a, i, exact) {
            n += 1;
        }
    }
    n
}

/// center を含む棒四(連続4、両端が空でどちらも五)があるか。`with` を指定すると、その点も連に含むこと。
fn has_straight_four_with_center(a: &mut Win, exact: bool, with: Option<usize>) -> bool {
    if a[C] != 1 {
        return false;
    }
    let (lo, hi) = run_len(a, C);
    if with.is_some_and(|q| q < lo || q > hi) {
        return false;
    }
    if hi - lo + 1 != 4 || lo == 0 || hi + 1 >= W {
        return false;
    }
    let (l, r) = (lo - 1, hi + 1);
    a[l] == 0
        && a[r] == 0
        && makes_five_with_center(a, l, exact)
        && makes_five_with_center(a, r, exact)
}

fn eval(a: &mut Win, exact: bool) -> (u8, u8) {
    debug_assert_eq!(a[C], 0);
    a[C] = 1;
    let (lo, hi) = run_len(a, C);
    let len = hi - lo + 1;
    let mut f = 0u8;
    let mut ex = 0u8;
    for start in 1..=C {
        let w = &a[start..start + 5];
        if !w.contains(&2) && w.iter().filter(|&&v| v == 1).count() >= 3 {
            f |= MAYBE3;
            break;
        }
    }
    for start in 1..=C {
        let w = &a[start..start + 5];
        if w.iter().filter(|&&v| v == 1).count() == 3
            && w.iter().filter(|&&v| v == 0).count() == 2
            && a[start - 1] != 1
            && a[start + 5] != 1
            && (0..5)
                .any(|i| w[i] == 0 && ((i > 0 && w[i - 1] == 1) || (i + 1 < 5 && w[i + 1] == 1)))
        {
            f |= CORE3;
            break;
        }
    }
    if len >= 5 {
        if exact && len > 5 {
            f |= OVERLINE;
        } else {
            f |= FIVE;
        }
    } else {
        let n5 = five_points_with_center(a, exact);
        if n5 >= 1 {
            f |= FOUR;
        }
        if n5 >= 2 {
            f |= FOUR2;
        }
        if has_straight_four_with_center(a, exact, None) {
            f |= STRAIGHT_FOUR;
        }
        {
            for i in 0..W {
                if a[i] == 0 {
                    a[i] = 1;
                    let s4 = has_straight_four_with_center(a, exact, Some(i));
                    a[i] = 0;
                    if s4 {
                        f |= THREE;
                        break;
                    }
                }
            }
        }
    }
    if f & (FIVE | OVERLINE | FOUR | THREE) == 0 {
        for start in C - 3..=C {
            let w = &a[start..start + 4];
            if a[start - 1] == 0 && a[start + 4] == 0
                && (!exact || (a[start - 2] != 1 && a[start + 5] != 1))
                && !w.contains(&2) && w.iter().filter(|&&v| v == 1).count() == 2
            {
                ex |= OPEN_TWO;
                break;
            }
        }
        if f & MAYBE3 != 0 {
            for start in 1..=C {
                let w = &a[start..start + 5];
                if (!exact || (a[start - 1] != 1 && a[start + 5] != 1))
                    && !w.contains(&2) && w.iter().filter(|&&v| v == 1).count() == 3
                {
                    ex |= SLEEP_THREE;
                    break;
                }
            }
        }
        if ex & (OPEN_TWO | SLEEP_THREE) == 0 {
            for start in 1..=C {
                let w = &a[start..start + 5];
                if !w.contains(&2) && w.iter().filter(|&&v| v == 1).count() == 2 {
                    ex |= CLOSED_TWO;
                    break;
                }
            }
        }
    }
    a[C] = 0;
    (f, ex)
}

pub struct Tables {
    /// [0]=黒ルール, [1]=白ルール。キーは3進(Board::window_key)
    pub t: [Vec<u8>; 2],
    /// 並べ替え用の補助フラグ(OPEN_TWO, SLEEP_THREE)。Board のキャッシュには載せない
    pub extra: [Vec<u8>; 2],
    /// 11bit マスク → Σ 3^i(ビット列から3進キーを作る)
    pub p3: [u32; 2048],
}

/// 自石マスク・塞がりマスク(各11bit)から3進キーを作る。
#[inline]
pub fn key3(p3: &[u32; 2048], own: u32, block: u32) -> u32 {
    p3[own as usize] + 2 * p3[block as usize]
}

fn build() -> Tables {
    let mut t = [vec![0u8; KEY3], vec![0u8; KEY3]];
    let mut extra = [vec![0u8; KEY3], vec![0u8; KEY3]];
    let mut p3 = [0u32; 2048];
    for (m, v) in p3.iter_mut().enumerate() {
        let mut pw = 1u32;
        for i in 0..11 {
            if m & (1 << i) != 0 {
                *v += pw;
            }
            pw *= 3;
        }
    }
    let mut a: Win = [0; W];
    // 中心以外の10マスを3進で全列挙(59049通り)
    let mut code = [0u8; 10];
    loop {
        let mut j = 0;
        let mut key = 0usize;
        let mut pw = 1usize;
        for i in 0..W {
            if i != C {
                a[i] = code[j];
                j += 1;
            } else {
                a[i] = 0;
            }
            key += a[i] as usize * pw;
            pw *= 3;
        }
        let (fb, eb) = eval(&mut a, true);
        let (fw, ew) = eval(&mut a, false);
        t[0][key] = fb;
        t[1][key] = fw;
        extra[0][key] = eb;
        extra[1][key] = ew;
        // 次の組み合わせ
        let mut k = 0;
        loop {
            if k == 10 {
                return Tables { t, extra, p3 };
            }
            code[k] += 1;
            if code[k] < 3 {
                break;
            }
            code[k] = 0;
            k += 1;
        }
    }
}

pub fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(build)
}

/// 空点 p に色 c を置いたときの、方向 d のフラグ。
#[inline]
pub fn flags(b: &Board, p: usize, d: usize, c: Color) -> u8 {
    tables().t[c.idx()][b.window_key(p, d, c) as usize]
}

/// 表を直接引く版(キャッシュとの照合テスト用)。
pub fn flags4_uncached(b: &Board, p: usize, c: Color) -> [u8; 4] {
    let t = &tables().t[c.idx()];
    [0, 1, 2, 3].map(|d| t[b.window_key(p, d, c) as usize])
}

/// 4方向のフラグ。
#[inline]
pub fn flags4(b: &Board, p: usize, c: Color) -> [u8; 4] {
    b.flags4(p, c)
}

/// 4方向の並べ替え用補助フラグ(OPEN_TWO, SLEEP_THREE)。必要時のみ表から直接引く。
#[inline]
pub fn extra_flags4(b: &Board, p: usize, c: Color) -> [u8; 4] {
    let t = &tables().extra[c.idx()];
    [0, 1, 2, 3].map(|d| t[b.window_key(p, d, c) as usize])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn win(s: &str) -> Win {
        // 'x'=自石, 'o'=塞がり, '.'=空, 11文字、中心(6文字目)は '.'
        let mut a = [0; W];
        for (i, ch) in s.chars().enumerate() {
            a[i] = match ch {
                'x' => 1,
                'o' => 2,
                _ => 0,
            };
        }
        a
    }

    #[test]
    fn basic_shapes() {
        let cases: &[(&str, (u8, u8), (u8, u8))] = &[
            // (窓, 黒の期待(基本, 補助), 白の期待(基本, 補助))
            ("...xx.xx...", (FIVE, 0), (FIVE, 0)),
            ("..xxx.xx...", (OVERLINE, 0), (FIVE, 0)),
            (
                "....x.xx...",
                (FOUR | FOUR2 | STRAIGHT_FOUR, 0),
                (FOUR | FOUR2 | STRAIGHT_FOUR, 0),
            ),
            ("...ox.xx...", (FOUR, 0), (FOUR, 0)),
            ("....x.x....", (THREE, 0), (THREE, 0)),
            ("...ox.x....", (0, SLEEP_THREE), (0, SLEEP_THREE)),
            ("....x......", (0, OPEN_TWO), (0, OPEN_TWO)),
            ("...x.......", (0, OPEN_TWO), (0, OPEN_TWO)),
            ("..x........", (0, OPEN_TWO), (0, OPEN_TWO)),
            (".x.........", (0, CLOSED_TWO), (0, CLOSED_TWO)),
            ("...ox......", (0, CLOSED_TWO), (0, CLOSED_TWO)),
            ("....x..x...", (THREE, 0), (THREE, 0)),
            // 右端に置くと6連: 黒は片側だけの四、白は棒四
            ("...xx.x.x..", (FOUR, 0), (FOUR | FOUR2 | STRAIGHT_FOUR, 0)),
            // 一線上の四四形
            ("..x.x.x.x..", (FOUR | FOUR2, 0), (FOUR | FOUR2, 0)),
            ("...x..xxx..", (FOUR, 0), (FOUR | FOUR2 | STRAIGHT_FOUR, 0)),
        ];
        for &(s, (eb, eeb), (ew, eew)) in cases {
            let mut a = win(s);
            let (fb, exb) = eval(&mut a, true);
            let (fw, exw) = eval(&mut a, false);
            assert_eq!((fb & !(MAYBE3 | CORE3), exb), (eb, eeb), "black {s}");
            assert_eq!((fw & !(MAYBE3 | CORE3), exw), (ew, eew), "white {s}");
        }
    }

    /// Board が使う性質を、表の全キーで確かめる((1) は今は使っていないが、表の健全性として残す):
    /// (1) 空点を塞いでも(相手が石を置いても)フラグのビットは増えない(0 は 0 のまま)
    /// (2) 中心以外の自石が1個以下ならフラグは 0
    /// (3) FIVE は「中心に置いた連の長さが 5(黒)/ 5 以上(白)」と同じ(Board::five_points_if のビット演算)
    #[test]
    fn table_properties_used_by_board() {
        let t = tables();
        let mut pw = [1usize; W];
        for i in 1..W {
            pw[i] = pw[i - 1] * 3;
        }
        for (own, blk) in (0u32..2048).flat_map(|o| (0u32..2048).map(move |b| (o, b))) {
            if own & blk != 0 || (own | blk) & (1 << C) != 0 {
                continue;
            }
            let key = key3(&t.p3, own, blk) as usize;
            for c in 0..2 {
                let f = t.t[c][key];
                if own.count_ones() <= 1 {
                    assert_eq!(f, 0, "few stones c={c} own={own:011b} blk={blk:011b}");
                }
                for j in 0..W {
                    if j != C && (own | blk) & (1 << j) == 0 {
                        let g = t.t[c][key + 2 * pw[j]];
                        assert_eq!(g & !f, 0, "monotone c={c} own={own:011b} blk={blk:011b} j={j}");
                    }
                }
                let x = own | (1 << C);
                let run = (!(x >> C)).trailing_zeros() + (!(x << (31 - C))).leading_zeros() - 1;
                let five = if c == 0 { run == 5 } else { run >= 5 };
                assert_eq!(f & FIVE != 0, five, "five c={c} own={own:011b}");
            }
        }
    }
}
