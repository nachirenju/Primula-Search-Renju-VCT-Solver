//! 黒の禁手(§3.4)。判定の正は renju-core `Position::forbidden`。
//! ここが持つのは「禁手でないことの十分条件」による前段フィルタとキャッシュだけ。

use crate::board::{Board, Color};
use crate::fasthash::FastMap;
use crate::geom::{geom, NO_LINE};
use crate::pattern::{flags4, CORE3, FIVE, FOUR, FOUR2, MAYBE3, OVERLINE, STRAIGHT_FOUR, THREE};
use renju_core::{Coord, PlayContext, Position, RuleSpec, Stone};

/// 前段判定の結果。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PreCheck {
    /// 禁手ではない(確定)。
    Safe,
    /// 長連・四四・単純三三で禁手(確定)。renju-core 呼び出し不要。
    Forbidden,
    /// 複雑な三三(達四点が禁手・五候補、または他方向棒四絡み)。renju-core で確認が必要。
    Maybe,
}

/// 方向 d で `THREE` が立つときの達四点の合法性チェック結果。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ThreeCheck {
    /// 確実に合法な達四点が1つ以上ある(=確実に三)。
    Confirmed,
    /// すべての達四点候補が長連・四四で確定禁手(=絶対に三にならない)。
    Invalid,
    /// 複雑な達四点があり renju-core で確認が必要。
    Maybe,
}

/// 方向 d で `THREE` が立つとき、p と組んで棒四になる達四点を調べる。
#[inline]
fn check_three_vitals(b: &Board, p: usize, d: usize) -> ThreeCheck {
    let g = geom();
    let (l, pos) = g.line_of[p][d];
    if l == NO_LINE {
        return ThreeCheck::Invalid;
    }
    let l = l as usize;
    let pos = pos as usize;
    let len = g.line_len[l] as usize;
    if len < 6 {
        return ThreeCheck::Invalid;
    }
    let [bb, wb] = b.line_bits(l);
    let own = bb | (1u16 << pos);
    let occ = own | wb;
    let lo_min = pos.saturating_sub(3).max(1);
    let lo_max = pos.min(len.saturating_sub(5));
    let mut saw_maybe = false;
    for lo in lo_min..=lo_max {
        // 棒四の両端 lo-1, lo+4 が空で、そのさらに外側が黒でない(=両端とも正確に五)
        if (occ & (1u16 << (lo - 1))) != 0 || (occ & (1u16 << (lo + 4))) != 0 {
            continue;
        }
        if lo >= 2 && (own & (1u16 << (lo - 2))) != 0 {
            continue;
        }
        if lo + 5 < len && (own & (1u16 << (lo + 5))) != 0 {
            continue;
        }
        let seg = 0xFu16 << lo;
        if (own & seg).count_ones() != 3 || (occ & seg).count_ones() != 3 {
            continue;
        }
        // seg 内の唯一の空点が達四点
        let vi = (seg & !occ).trailing_zeros() as usize;
        let vital = g.line_cells[l][vi] as usize;
        let vf = flags4(b, vital, Color::Black);
        let mut has_five = false;
        let mut forbidden_other = false;
        let mut c3 = 0u8;
        for (d2, &x) in vf.iter().enumerate() {
            if d2 == d {
                continue;
            }
            if x & FIVE != 0 {
                has_five = true;
                break;
            }
            // vital 自身が方向 d で棒四を作るため、他方向に長連または四があれば確定で禁手(長連/四四)
            if x & (OVERLINE | FOUR) != 0 {
                forbidden_other = true;
            }
            if x & CORE3 != 0 {
                c3 += 1;
            }
        }
        if has_five {
            // 他方向で五になる点は禁手ではないが、詳細判定は安全側で Maybe
            saw_maybe = true;
        } else if forbidden_other {
            // この達四点は長連または四四で確定禁手 → 達四点として無効
            continue;
        } else if c3 <= 1 {
            return ThreeCheck::Confirmed;
        } else {
            saw_maybe = true;
        }
    }
    if saw_maybe {
        ThreeCheck::Maybe
    } else {
        ThreeCheck::Invalid
    }
}

/// 方向 d が `CORE3` のみ(`THREE` なし)のとき、近傍 ±4 の空点に他方向の棒四完成点があるか。
/// なければ renju-core の `valid_straight_four(vital)` を満たし得ないので三にならない。
#[inline]
fn has_cross_straight_four(b: &Board, p: usize, d: usize) -> bool {
    let g = geom();
    let (l, pos) = g.line_of[p][d];
    if l == NO_LINE {
        return false;
    }
    let l = l as usize;
    let len = g.line_len[l] as usize;
    let [bb, wb] = b.line_bits(l);
    let occ = bb | wb;
    let lo = (pos as usize).saturating_sub(4);
    let hi = (pos as usize + 4).min(len - 1);
    for i in lo..=hi {
        if i == pos as usize || (occ & (1u16 << i)) != 0 {
            continue;
        }
        let q = g.line_cells[l][i] as usize;
        let qf = flags4(b, q, Color::Black);
        for (d2, &x) in qf.iter().enumerate() {
            if d2 != d && x & STRAIGHT_FOUR != 0 {
                return true;
            }
        }
    }
    false
}

#[inline]
fn precheck(b: &Board, p: usize) -> PreCheck {
    let f = flags4(b, p, Color::Black);
    if f.iter().any(|&x| x & FIVE != 0) {
        return PreCheck::Safe; // 五を同時に作る手は禁手でない
    }
    if f.iter().any(|&x| x & OVERLINE != 0) {
        return PreCheck::Forbidden; // 長連は確定で禁手
    }
    // 四の数(一線上の四四は2と数える)と三の方向数
    let mut fours = 0;
    let mut core3_mask = 0u8;
    let mut three_mask = 0u8;
    for (d, &x) in f.iter().enumerate() {
        if x & FOUR != 0 {
            fours += if x & FOUR2 != 0 && x & STRAIGHT_FOUR == 0 {
                2
            } else {
                1
            };
        }
        if x & CORE3 != 0 {
            core3_mask |= 1 << d;
        }
        if x & THREE != 0 {
            three_mask |= 1 << d;
        }
    }
    if fours >= 2 {
        return PreCheck::Forbidden; // 四四は確定で禁手
    }
    if core3_mask.count_ones() < 2 {
        return PreCheck::Safe;
    }
    // 1) THREE が2方向以上ある場合、達四点が確実に合法な三が2方向以上なら単純三三で禁手確定
    // 2) 盤上に黒の五の点がないとき、CORE3 のみ(THREE なし)の方向は、近傍空点に他方向の棒四が
    //    なければ renju-core の valid_straight_four(vital) を満たし得ないため三にならない。
    let has_black_five = b.has_five_point(Color::Black);
    let mut confirmed = 0u8;
    let mut possible = 0u8;
    for d in 0..4 {
        let bit = 1u8 << d;
        if three_mask & bit != 0 {
            match check_three_vitals(b, p, d) {
                ThreeCheck::Confirmed => {
                    possible += 1;
                    confirmed += 1;
                    if confirmed >= 2 {
                        return PreCheck::Forbidden;
                    }
                }
                ThreeCheck::Maybe => {
                    possible += 1;
                }
                ThreeCheck::Invalid => {
                    // 達四点がすべて確定禁手でも、他方向棒四や黒五点絡みの例外があり得る場合のみ保守的に扱う
                    if has_black_five || has_cross_straight_four(b, p, d) {
                        possible += 1;
                    }
                }
            }
        } else if core3_mask & bit != 0 && (has_black_five || has_cross_straight_four(b, p, d)) {
            possible += 1;
        }
    }
    if possible < 2 {
        PreCheck::Safe
    } else {
        PreCheck::Maybe // 複雑な三三のみ renju-core で確認
    }
}

/// 前段フィルタ(forbidden_sensitive 用の保守的上位集合)。
/// false なら黒が p に打っても禁手ではない(確定)。
#[inline]
pub fn may_be_forbidden(b: &Board, p: usize) -> bool {
    let f = flags4(b, p, Color::Black);
    if f.iter().any(|&x| x & FIVE != 0) {
        return false; // 五を同時に作る手は禁手でない
    }
    if f.iter().any(|&x| x & OVERLINE != 0) {
        return true;
    }
    let mut fours = 0;
    let mut threes = 0;
    for &x in &f {
        if x & FOUR != 0 {
            fours += if x & FOUR2 != 0 && x & STRAIGHT_FOUR == 0 {
                2
            } else {
                1
            };
        }
        if x & CORE3 != 0 {
            threes += 1;
        }
    }
    fours >= 2 || threes >= 2
}

/// 旧フィルタ(MAYBE3 による広い上位集合)。テストで新フィルタと比較する。
pub fn may_be_forbidden_loose(b: &Board, p: usize) -> bool {
    let f = flags4(b, p, Color::Black);
    if f.iter().any(|&x| x & FIVE != 0) {
        return false;
    }
    if f.iter().any(|&x| x & OVERLINE != 0) {
        return true;
    }
    if f.iter().any(|&x| x & FOUR2 != 0 && x & STRAIGHT_FOUR == 0) {
        return true;
    }
    f.iter().filter(|&&x| x & MAYBE3 != 0).count() >= 2
}

/// renju-core を直接呼ぶ(フィルタなし)。
pub fn core_forbidden(b: &Board, p: usize) -> Option<renju_core::ForbiddenKind> {
    let pos = Position::new(
        b.to_core(),
        Stone::Black,
        RuleSpec::Renju,
        PlayContext::FreePlay,
    );
    pos.forbidden(Coord::from_index(p).expect("index < 225"))
        .expect("empty point")
}

/// 前段フィルタ + (局面hash, 点) キャッシュ付きの禁手判定。
#[derive(Default)]
pub struct ForbiddenCache {
    map: FastMap<(u64, u8), bool>,
    pub core_calls: u64,
    pub hits: u64,
}

impl ForbiddenCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// 黒が空点 p に打つと禁手か。
    pub fn is_forbidden(&mut self, b: &Board, p: usize) -> bool {
        debug_assert!(b.is_empty(p));
        match precheck(b, p) {
            PreCheck::Safe => return false,
            PreCheck::Forbidden => return true,
            PreCheck::Maybe => {}
        }
        let key = (b.hash(), p as u8);
        if let Some(&v) = self.map.get(&key) {
            self.hits += 1;
            return v;
        }
        self.core_calls += 1;
        let v = core_forbidden(b, p).is_some();
        if self.map.len() > 1 << 20 {
            self.map.clear();
        }
        self.map.insert(key, v);
        v
    }
}
