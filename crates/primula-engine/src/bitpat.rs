//! 窓パターン表(pattern.rs)の一部を、線1本の全位置について一度にビット演算で求める試作。
//!
//! 表は着手点 q の ±5(11マス)だけを見る。窓の外の石は数えない(連の長さは窓の端で打ち切る)。
//! ここでもその打ち切りを同じように再現し、表と完全に一致させる(tests/bitpat_exhaustive.rs で
//! 長さ 5〜15 の線の全状態を総当たりして確認する)。
//!
//! 試作の結果(v0.22): 表と完全一致はしたが、表引きより遅かったので探索には使っていない。
//!
//! 位置 i(0..len)をビット i で表す。own = 自石、blk = 相手の石(線の外は呼び出し側で除く)。

#![allow(clippy::needless_range_loop)]

/// 1本の線について、空点ごとのフラグをマスクで返す: (五, 長連, 四, 四が2つ以上)。
/// exact = 黒ルール(五は正確に5、6以上は長連)。
#[inline]
pub fn line_masks(own: u32, blk: u32, len: u32, exact: bool) -> (u32, u32, u32, u32) {
    let line = (1u32 << len) - 1;
    let o = own & line;
    let e = !(own | blk) & line;
    // l[j]: q の左 j マスがすべて自石(j = 0..=5)。r[j]: 右 j マス
    let mut l = [0u32; 7];
    let mut r = [0u32; 7];
    l[0] = u32::MAX;
    r[0] = u32::MAX;
    for j in 1..=6 {
        l[j] = l[j - 1] & (o << j);
        r[j] = r[j - 1] & (o >> j);
    }
    // q に置いた連の長さ(窓の中で数える: 左右それぞれ最大5)が n 以上
    let ge = |n: usize| -> u32 {
        let mut m = 0;
        for a in 0..n.min(6) {
            let b = n - 1 - a;
            if b <= 5 {
                m |= l[a] & r[b];
            }
        }
        m
    };
    let ge5 = ge(5);
    let ge6 = ge(6);
    let (five, over) = if exact {
        (ge5 & !ge6 & e, ge6 & e)
    } else {
        (ge5 & e, 0)
    };
    // 左右の連がちょうど a(窓の端=5 で打ち切り)
    let lx = |a: usize| if a >= 5 { l[5] } else { l[a] & !l[a + 1] };
    let rx = |a: usize| if a >= 5 { r[5] } else { r[a] & !r[a + 1] };
    // 四: q に置いた後、空点 i = q+k(k=±1..±4)にも置くと、q を含む連が五(黒は正確に5)になる。
    // k = ±5 では q と i の間が4マス全部自石 → q に置いた時点で連が5以上(五の側で扱う)。
    // i の先の連は、q の側の連をずらして求める(i = q+k の右の b マス = r[b] を k ずらしたもの)。
    let (mut one, mut two) = (0u32, 0u32);
    for k in 1..=4usize {
        let cap = 5 - k; // i の先で窓に入るマス数
        let need = 4 - k; // q の外側の連(q の反対側 a + i の先 b)の合計
                          // 右側 i = q+k: q+1..q+k-1 が自石、i が空
        let mut m = 0;
        for a in 0..=need {
            let b = need - a;
            if b > cap {
                continue;
            }
            m |= if exact {
                let rb = if b >= cap {
                    r[cap] >> k
                } else {
                    (r[b] & !r[b + 1]) >> k
                };
                lx(a) & rb
            } else {
                l[a] & (r[b] >> k)
            };
        }
        let fk = (e >> k) & r[k - 1] & m;
        two |= one & fk;
        one |= fk;
        // 左側 i = q-k
        let mut m = 0;
        for b in 0..=need {
            let a = need - b;
            if a > cap {
                continue;
            }
            m |= if exact {
                let la = if a >= cap {
                    l[cap] << k
                } else {
                    (l[a] & !l[a + 1]) << k
                };
                la & rx(b)
            } else {
                (l[a] << k) & r[b]
            };
        }
        let fk = (e << k) & l[k - 1] & m;
        two |= one & fk;
        one |= fk;
    }
    // 四は「置いた時点で五・長連でない」ときだけ(表と同じ)
    let not5 = !ge5;
    (five, over, one & not5 & e, two & not5 & e)
}
