//! 脅し手の生成と分類(§0.1, §5.2)。
//!
//! 脅し = 四、またはパスを仮定すると攻め側にVCFがある手。ラベルは表示と初期値用。

use crate::board::{bits_iter, Board, Color};
use crate::geom::geom;
use crate::pattern::{flags4, FOUR, STRAIGHT_FOUR, THREE};
use crate::vcf::{Finish, Vcf, VcfLine, VcfResult};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ThreatKind {
    Four,
    OpenThree,
    Mise,
    Fukumi,
}

impl ThreatKind {
    pub fn short_ja(self) -> &'static str {
        match self {
            ThreatKind::Four => "四",
            ThreatKind::OpenThree => "三",
            ThreatKind::Mise => "ミ",
            ThreatKind::Fukumi => "フ",
        }
    }
}

#[derive(Clone, Debug)]
pub enum Classified {
    /// 脅し。四以外はパス後のVCF手順を伴う。
    Threat(ThreatKind, Option<VcfLine>),
    NotThreat,
    /// VCF予算切れで判定できない(保留, §5.2-3)。
    Unknown,
}

/// 攻め手の候補集合 C(§5.2-1): 攻め側の石から同一線上で距離4以内 ∪ 全石からチェビシェフ距離2以内の空点。
pub fn candidates(b: &Board, att: Color) -> Vec<usize> {
    let g = geom();
    let mut mark = [0; 4];
    let mut occupied = [0; 4];
    let own = crate::board::cell_of(att);
    for &h in b.history() {
        let s = h as usize;
        occupied[s >> 6] |= 1 << (s & 63);
        crate::vcf::or_zone(&mut mark, &g.near2[s]);
        if b.get(s) == own {
            crate::vcf::or_zone(&mut mark, &g.attack_near4[s]);
        }
    }
    bits_iter(std::array::from_fn(|i| mark[i] & !occupied[i])).collect()
}

/// パス後VCF手順からラベルを決める。
pub fn label_from_line(b: &Board, m: usize, att: Color, line: &VcfLine) -> ThreatKind {
    let three = flags4(b, m, att).iter().any(|&f| f & THREE != 0);
    let n = line.attacker_moves();
    if three && n <= 1 && matches!(line.finish, Finish::DoubleFour(_)) {
        ThreatKind::OpenThree
    } else if n <= 2 {
        ThreatKind::Mise
    } else {
        ThreatKind::Fukumi
    }
}

/// 攻め側 att が空点 m に打つ手を分類する。防御側に五の点がない局面で呼ぶ。
/// 黒の禁手は呼び出し側で除く。
pub fn classify(b: &mut Board, att: Color, m: usize, vcf: &mut Vcf, budget: u64) -> Classified {
    classify_hint(b, att, m, vcf, budget, None)
}

/// classify に、パス後VCFの候補手順 hint(例: 兄弟節点で見つかった手順)を先に試す版。
pub fn classify_hint(
    b: &mut Board,
    att: Color,
    m: usize,
    vcf: &mut Vcf,
    budget: u64,
    hint: Option<&VcfLine>,
) -> Classified {
    classify_with(b, att, m, vcf, budget, hint, |_, _| {})
}

pub(crate) fn classify_with(
    b: &mut Board,
    att: Color,
    m: usize,
    vcf: &mut Vcf,
    budget: u64,
    hint: Option<&VcfLine>,
    on_found: impl FnOnce(&mut Board, &VcfLine),
) -> Classified {
    let flags = flags4(b, m, att);
    if flags.iter().any(|&f| f & FOUR != 0) {
        return Classified::Threat(ThreatKind::Four, None);
    }
    b.play(m, att);
    if flags.iter().any(|&f| f & THREE != 0) {
        if let Some(line) = open_three_line(b, m, att, flags, vcf) {
            on_found(b, &line);
            b.undo();
            return Classified::Threat(ThreatKind::OpenThree, Some(line));
        }
    }
    let r = match hint {
        Some(h) if vcf.follow_line(b, att, h) => VcfResult::Found(h.clone()),
        _ => vcf.search_extra(b, att, budget, Some(m)),
    };
    if let VcfResult::Found(line) = &r {
        on_found(b, line);
    }
    b.undo();
    match r {
        VcfResult::Found(line) => {
            let k = label_from_line(b, m, att, &line);
            Classified::Threat(k, Some(line))
        }
        VcfResult::NotFound => Classified::NotThreat,
        VcfResult::Unknown => Classified::Unknown,
    }
}

/// 着手済みの m を含む三について、その方向の達四点だけを調べる。
fn open_three_line(
    b: &Board,
    m: usize,
    att: Color,
    flags: [u8; 4],
    vcf: &mut Vcf,
) -> Option<VcfLine> {
    if b.five_bits(att).iter().any(|&word| word != 0) {
        return None;
    }
    let def_fives = b.five_bits(att.opp());
    let mut def_fives = bits_iter(def_fives);
    let forced = def_fives.next();
    if def_fives.next().is_some() {
        return None;
    }

    let g = geom();
    for (d, flag) in flags.into_iter().enumerate() {
        if flag & THREE == 0 {
            continue;
        }
        let (line, pos) = g.line_of[m][d];
        let (line, pos) = (line as usize, pos as usize);
        let [black, white] = b.line_bits(line);
        let own = if att == Color::Black { black } else { white };
        let occupied = black | white;
        for lo in pos.saturating_sub(3).max(1)..=pos.min(g.line_len[line] as usize - 5) {
            let segment = 0xfu16 << lo;
            let gap = segment & !occupied;
            if (own & segment).count_ones() != 3 || gap == 0 {
                continue;
            }
            let ends = (1u16 << (lo - 1)) | (1u16 << (lo + 4));
            if occupied & ends != 0 {
                continue;
            }
            if att == Color::Black
                && ((lo >= 2 && own & (1u16 << (lo - 2)) != 0) || (own & (1u16 << (lo + 5)) != 0))
            {
                continue;
            }
            let vital = g.line_cells[line][gap.trailing_zeros() as usize] as usize;
            if forced.is_some_and(|p| p != vital)
                || flags4(b, vital, att)[d] & STRAIGHT_FOUR == 0
                || (att == Color::Black && vcf.forbidden.is_forbidden(b, vital))
            {
                continue;
            }
            let mut stops = Vec::with_capacity(4);
            b.five_points_if(vital, att, 0xf, &mut stops);
            return Some(VcfLine {
                moves: vec![vital],
                finish: Finish::DoubleFour(stops),
            });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geom::idx;

    #[test]
    fn candidate_masks_preserve_board_edges_and_short_diagonals() {
        let g = geom();
        let mut b = Board::new();
        for p in 0..crate::geom::CELLS {
            b.play(p, Color::Black);
            let (px, py) = crate::geom::xy(p);
            for att in [Color::Black, Color::White] {
                let actual = candidates(&b, att);
                let expected: Vec<_> = (0..crate::geom::CELLS)
                    .filter(|&q| {
                        let (qx, qy) = crate::geom::xy(q);
                        let nearby = (px - qx).abs().max((py - qy).abs()) <= 2;
                        let aligned = g.line_of[p].iter().zip(g.line_of[q]).any(
                            |(&(line, pos), (other_line, other_pos))| {
                                line != crate::geom::NO_LINE
                                    && line == other_line
                                    && pos.abs_diff(other_pos) <= 4
                            },
                        );
                        q != p && (nearby || (att == Color::Black && aligned))
                    })
                    .collect();
                assert_eq!(actual, expected);
            }
            b.undo();
        }
    }

    #[test]
    fn open_three_is_classified_without_vcf_budget() {
        for att in [Color::Black, Color::White] {
            let mut b = Board::new();
            b.play(idx(6, 7), att);
            b.play(idx(9, 7), att);
            let m = idx(7, 7);
            let vital = idx(8, 7);
            let mut vcf = Vcf::new();
            let Classified::Threat(ThreatKind::OpenThree, Some(line)) =
                classify(&mut b, att, m, &mut vcf, 0)
            else {
                panic!("the legal open three must be found before VCF search");
            };
            assert!(b.is_empty(m));
            assert_eq!(line.moves, vec![vital]);
            b.play(m, att);
            assert!(vcf.follow_line(&mut b, att, &line));
        }
    }

    #[test]
    fn forbidden_straight_four_does_not_make_an_open_three() {
        let mut b = Board::new();
        for (x, y) in [(6, 7), (9, 7), (8, 5), (8, 6), (8, 8)] {
            b.play(idx(x, y), Color::Black);
        }
        let m = idx(7, 7);
        assert!(flags4(&b, m, Color::Black).iter().any(|&f| f & THREE != 0));
        let mut vcf = Vcf::new();
        assert!(matches!(
            classify(&mut b, Color::Black, m, &mut vcf, 0),
            Classified::Unknown
        ));
    }
}
