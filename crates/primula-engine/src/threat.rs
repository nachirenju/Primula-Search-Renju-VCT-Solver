//! 脅し手の生成と分類(§0.1, §5.2)。
//!
//! 脅し = 四、またはパスを仮定すると攻め側にVCFがある手。ラベルは表示と初期値用。

use crate::board::{Board, Color};
use crate::geom::{geom, xy, CELLS, NO_LINE};
use crate::pattern::{flags4, FOUR, THREE};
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
    let mut mark = [false; CELLS];
    let own = crate::board::cell_of(att);
    for &h in b.history() {
        let s = h as usize;
        let (x, y) = xy(s);
        for dy in -2..=2 {
            for dx in -2..=2 {
                let (nx, ny) = (x + dx, y + dy);
                if crate::geom::on_board(nx, ny) {
                    mark[crate::geom::idx(nx, ny)] = true;
                }
            }
        }
        if b.get(s) == own {
            for d in 0..4 {
                let (l, pos) = g.line_of[s][d];
                if l == NO_LINE {
                    continue;
                }
                let len = g.line_len[l as usize] as i32;
                for k in -4i32..=4 {
                    let i = pos as i32 + k;
                    if (0..len).contains(&i) {
                        mark[g.line_cells[l as usize][i as usize] as usize] = true;
                    }
                }
            }
        }
    }
    (0..CELLS).filter(|&p| mark[p] && b.is_empty(p)).collect()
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
    if flags4(b, m, att).iter().any(|&f| f & FOUR != 0) {
        return Classified::Threat(ThreatKind::Four, None);
    }
    b.play(m, att);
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
