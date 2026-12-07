//! 証明木(§6)。JSON へは手書きで書き出す(外部crateなし)。

use crate::fasthash::FastMap;
use crate::threat::ThreatKind;
use crate::vcf::{Finish, VcfLine};
use renju_core::Coord;
use std::sync::Arc;

/// 攻め側の手番の部分証明。
#[derive(Clone, Debug)]
pub enum OrProof {
    /// ここから VCF(四の連続)で勝ち。
    Vcf(VcfLine),
    /// 脅し手 mv を打つ。防御側の本当の防御手それぞれに部分証明がある。
    Move {
        mv: usize,
        kind: ThreatKind,
        replies: AndProof,
    },
}

/// 防御側の手番の部分証明。
#[derive(Clone, Debug)]
pub enum AndProof {
    /// 防御側が止められない(直前の四の止め点が2つ以上、または止め点が黒の禁手)。
    Win(Finish),
    /// 本当の防御手と、それぞれへの攻め側の応手。ここに無い手は攻め側の VCF で負ける。
    Replies(Arc<[(usize, OrProof)]>),
}

pub type ProofTree = OrProof;

fn lbl(p: usize) -> String {
    Coord::from_index(p).map(|c| c.label()).unwrap_or_default()
}

fn finish_json(f: &Finish) -> String {
    match f {
        Finish::Five(p) => format!("{{\"five\":\"{}\"}}", lbl(*p)),
        Finish::DoubleFour(ps) => format!(
            "{{\"doubleFour\":[{}]}}",
            ps.iter()
                .map(|&p| format!("\"{}\"", lbl(p)))
                .collect::<Vec<_>>()
                .join(",")
        ),
        Finish::ForbiddenStop(p) => format!("{{\"forbiddenStop\":\"{}\"}}", lbl(*p)),
    }
}

fn line_json(l: &VcfLine) -> String {
    format!(
        "{{\"vcf\":[{}],\"finish\":{}}}",
        l.moves
            .iter()
            .map(|&p| format!("\"{}\"", lbl(p)))
            .collect::<Vec<_>>()
            .join(","),
        finish_json(&l.finish)
    )
}

impl OrProof {
    pub fn to_json(&self) -> String {
        match self {
            OrProof::Vcf(l) => line_json(l),
            OrProof::Move { mv, kind, replies } => format!(
                "{{\"move\":\"{}\",\"kind\":\"{:?}\",\"replies\":{}}}",
                lbl(*mv),
                kind,
                replies.to_json()
            ),
        }
    }

    /// 詰め連珠の手数(受けが最も粘ったとき): 攻め側の手を1手ずつ数え、最後の四追い(VCF)はまとめて1手。
    /// 四だけでつながる部分(止められない四で終わる、または四のあとが四追いだけ)も四追いとして1手。
    pub fn puzzle_depth(&self) -> usize {
        self.puzzle(&mut FastMap::default()).0
    }

    /// (手数, 四追いだけか)
    fn puzzle(&self, memo: &mut FastMap<usize, (usize, bool)>) -> (usize, bool) {
        match self {
            OrProof::Vcf(_) => (1, true),
            OrProof::Move { kind, replies, .. } => {
                let four = *kind == ThreatKind::Four;
                let (child, all_vcf) = match replies {
                    AndProof::Win(_) => (0, true),
                    AndProof::Replies(v) if v.is_empty() => (1, true), // どの受けも四追いで負ける
                    AndProof::Replies(v) => {
                        let key = Arc::as_ptr(v) as *const () as usize;
                        if let Some(&r) = memo.get(&key) {
                            r
                        } else {
                            let mut depth = 0;
                            let mut all = true;
                            for (_, p) in v.iter() {
                                let (d, pure) = p.puzzle(memo);
                                depth = depth.max(d);
                                all &= pure;
                            }
                            memo.insert(key, (depth, all));
                            (depth, all)
                        }
                    }
                };
                if four && all_vcf {
                    (1, true)
                } else {
                    (child + 1, false)
                }
            }
        }
    }

    /// 攻め側の最大手数(VCF を含む)。
    pub fn depth(&self) -> usize {
        self.measure(&mut FastMap::default(), false)
    }

    fn measure(&self, memo: &mut FastMap<usize, usize>, size: bool) -> usize {
        match self {
            OrProof::Vcf(l) if size => 1 + l.moves.len(),
            OrProof::Vcf(l) => l.attacker_moves(),
            OrProof::Move { replies, .. } => replies.measure(memo, size).saturating_add(1),
        }
    }

    /// 部分木の節点数。
    pub fn size(&self) -> usize {
        self.measure(&mut FastMap::default(), true)
    }
}

impl AndProof {
    pub fn to_json(&self) -> String {
        match self {
            AndProof::Win(f) => format!("{{\"win\":{}}}", finish_json(f)),
            AndProof::Replies(v) => format!(
                "[{}]",
                v.iter()
                    .map(|(d, o)| format!(
                        "{{\"defence\":\"{}\",\"then\":{}}}",
                        lbl(*d),
                        o.to_json()
                    ))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        }
    }
    pub fn depth(&self) -> usize {
        self.measure(&mut FastMap::default(), false)
    }
    pub fn size(&self) -> usize {
        self.measure(&mut FastMap::default(), true)
    }

    fn measure(&self, memo: &mut FastMap<usize, usize>, size: bool) -> usize {
        let AndProof::Replies(replies) = self else {
            return usize::from(size);
        };
        let key = Arc::as_ptr(replies) as *const () as usize;
        if let Some(&value) = memo.get(&key) {
            return value;
        }
        let children = replies.iter().map(|(_, proof)| proof.measure(memo, size));
        let value = if size {
            children.fold(1usize, usize::saturating_add)
        } else {
            children.max().unwrap_or(0)
        };
        memo.insert(key, value);
        value
    }
}
