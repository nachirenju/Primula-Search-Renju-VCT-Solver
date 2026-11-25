//! 手番側の合法な受けを、相手の VCF と VCT で調べる。

use crate::fasthash::FastMap;
use crate::vcf::{Vcf, VcfLine, VcfResult};
use crate::{solve_vct, AndProof, Board, OrProof, SolveOptions, ThreatKind, VctStatus};
use renju_core::{Coord, MoveEffect, Position, Stone};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PassThreat {
    Found,
    None,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReplyStatus {
    Safe,
    NotFound,
    VcfStopped,
    Lost { before_vcf: usize },
    Unknown,
}

pub struct DefenceReport {
    pub threat: PassThreat,
    pub replies: Vec<(Coord, ReplyStatus)>,
    pub cancelled: bool,
}

pub fn classify_last_attack(
    position: &Position,
    last: Coord,
    deadline: Instant,
    cancel: Arc<AtomicBool>,
) -> Option<ThreatKind> {
    let attacker = position.side_to_move().other();
    let mut cells = *position.board().cells();
    let stone = if attacker == Stone::Black { 1 } else { 2 };
    if cells[last.index()] != stone {
        return None;
    }
    cells[last.index()] = 0;
    let base = renju_core::Board::try_from_cells(&cells).ok()?;
    let mut board = Board::from_core(&base);
    let mut vcf = Vcf::with_table(14);
    vcf.set_limits(deadline, cancel);
    match crate::threat::classify(&mut board, attacker.into(), last.index(), &mut vcf, 20_000) {
        crate::threat::Classified::Threat(kind, _) => Some(kind),
        _ => None,
    }
}

fn threat_rank(kind: ThreatKind) -> u8 {
    match kind {
        ThreatKind::Four => 3,
        ThreatKind::OpenThree => 2,
        ThreatKind::Mise => 1,
        ThreatKind::Fukumi => 0,
    }
}

/// 受け `reply` が、直前の攻め `last`(種別 `kind`)の脅しを弱める・消すかを調べる。
/// 判定できない場合は false。
pub fn reply_weakens_last(
    position: &Position,
    reply: Coord,
    last: Coord,
    kind: ThreatKind,
    deadline: Instant,
    cancel: Arc<AtomicBool>,
) -> bool {
    if kind == ThreatKind::Four {
        return false;
    }
    let defender = position.side_to_move();
    let attacker = defender.other();
    let mut cells = *position.board().cells();
    let a = if attacker == Stone::Black { 1 } else { 2 };
    if cells[last.index()] != a || cells[reply.index()] != 0 {
        return false;
    }
    cells[last.index()] = 0;
    cells[reply.index()] = if defender == Stone::Black { 1 } else { 2 };
    let Ok(base) = renju_core::Board::try_from_cells(&cells) else {
        return false;
    };
    let mut board = Board::from_core(&base);
    // 三は、直前の石が開いた三を作っているか(THREE)で判定し、受けでそれが消えれば有効。
    let three = |b: &Board| crate::pattern::flags4(b, last.index(), attacker.into()).iter().any(|&f| f & crate::pattern::THREE != 0);
    let mut without = *position.board().cells();
    without[last.index()] = 0;
    let before = renju_core::Board::try_from_cells(&without)
        .map(|w| three(&Board::from_core(&w)))
        .unwrap_or(false);
    if before {
        return !three(&board);
    }
    let mut vcf = Vcf::with_table(12);
    vcf.set_limits(deadline, cancel);
    match crate::threat::classify(&mut board, attacker.into(), last.index(), &mut vcf, 20_000) {
        crate::threat::Classified::NotThreat => true,
        crate::threat::Classified::Threat(k, _) => threat_rank(k) < threat_rank(kind),
        crate::threat::Classified::Unknown => false,
    }
}

fn before_vcf(proof: &OrProof, memo: &mut FastMap<usize, (bool, usize)>) -> (bool, usize) {
    let OrProof::Move { kind, replies, .. } = proof else {
        return (true, 0);
    };
    let (children_pure, longest) = match replies {
        AndProof::Win(_) => (true, 0),
        AndProof::Replies(children) => {
            let key = Arc::as_ptr(children) as *const () as usize;
            if let Some(&value) = memo.get(&key) {
                value
            } else {
                let value = children.iter().fold((true, 0), |(pure, max), (_, child)| {
                    let (child_pure, length) = before_vcf(child, memo);
                    (pure && child_pure, max.max(length))
                });
                memo.insert(key, value);
                value
            }
        }
    };
    let pure = *kind == ThreatKind::Four && children_pure;
    (pure, if pure { 0 } else { 1 + longest })
}

pub(crate) fn implicit_reply(b: &mut Board, attacker: Stone) -> Option<(Coord, VcfLine)> {
    let defender = attacker.other();
    let position = Position::new(
        b.to_core(),
        defender,
        renju_core::RuleSpec::Renju,
        renju_core::PlayContext::FreePlay,
    );
    let mut vcf = Vcf::with_table(14);
    let deadline = Instant::now() + Duration::from_millis(200);
    vcf.set_limits(deadline, Arc::new(AtomicBool::new(false)));
    for i in 0..225 {
        if Instant::now() >= deadline {
            break;
        }
        let c = Coord::from_index(i).unwrap();
        if position.inspect(c) != Ok(MoveEffect::Continue) {
            continue;
        }
        b.play(i, defender.into());
        let result = vcf.search(b, attacker.into(), 2_000_000);
        b.undo();
        if let VcfResult::Found(line) = result {
            return Some((c, line));
        }
    }
    None
}

pub fn search(position: &Position, limit: Duration, cancel: Arc<AtomicBool>) -> DefenceReport {
    let deadline = Instant::now() + limit;
    let stopped = || cancel.load(Ordering::Relaxed) || Instant::now() >= deadline;
    let defender = position.side_to_move();
    let attacker = defender.other();
    let mut board = Board::from_core(position.board());
    let mut vcf = Vcf::with_table(16);
    vcf.set_limits(deadline, cancel.clone());
    let mut report = DefenceReport {
        threat: PassThreat::Unknown,
        replies: Vec::new(),
        cancelled: false,
    };
    let pass = match vcf.search(&mut board, attacker.into(), u64::MAX) {
        VcfResult::Found(line)
            if crate::verify::replay_vcf(position.board(), attacker, &line).is_ok() =>
        {
            report.threat = PassThreat::Found;
            line
        }
        other => {
            if other == VcfResult::NotFound {
                report.threat = PassThreat::None;
            }
            report.cancelled = cancel.load(Ordering::Relaxed);
            return report;
        }
    };
    for i in 0..225 {
        let c = Coord::from_index(i).unwrap();
        let Ok(effect) = position.inspect(c) else {
            continue;
        };
        let status = if effect == MoveEffect::Continue {
            ReplyStatus::Unknown
        } else {
            ReplyStatus::Safe
        };
        report.replies.push((c, status));
    }
    // 既知の VCF が通る受けを先に除外し、残りに VCT の予算を配る。
    for (c, status) in &mut report.replies {
        if stopped() {
            break;
        }
        if *status != ReplyStatus::Unknown {
            continue;
        }
        board.play(c.index(), defender.into());
        let result = if let Some(line) = vcf.follow_line_trace(&mut board, attacker.into(), &pass) {
            VcfResult::Found(line)
        } else {
            vcf.search(&mut board, attacker.into(), 2_000)
        };
        match result {
            VcfResult::Found(line)
                if crate::verify::replay_vcf(&board.to_core(), attacker, &line).is_ok() =>
            {
                *status = ReplyStatus::Lost { before_vcf: 0 };
            }
            VcfResult::NotFound => *status = ReplyStatus::VcfStopped,
            _ => {}
        }
        board.undo();
    }
    let mut slice = Duration::from_millis(125);
    while !stopped()
        && report
            .replies
            .iter()
            .any(|(_, s)| matches!(s, ReplyStatus::Unknown | ReplyStatus::VcfStopped))
    {
        for (c, status) in &mut report.replies {
            if stopped() {
                break;
            }
            if !matches!(status, ReplyStatus::Unknown | ReplyStatus::VcfStopped) {
                continue;
            }
            board.play(c.index(), defender.into());
            if *status == ReplyStatus::Unknown {
                match vcf.search(&mut board, attacker.into(), 20_000) {
                    VcfResult::NotFound => *status = ReplyStatus::VcfStopped,
                    VcfResult::Found(line)
                        if crate::verify::replay_vcf(&board.to_core(), attacker, &line).is_ok() =>
                    {
                        *status = ReplyStatus::Lost { before_vcf: 0 };
                        board.undo();
                        continue;
                    }
                    _ => {}
                }
            }
            let next = Position::new(
                board.to_core(),
                attacker,
                position.rules(),
                position.context(),
            );
            board.undo();
            let options = SolveOptions {
                time_limit: slice.min(deadline.saturating_duration_since(Instant::now())),
                tt_entries_log2: 18,
                ..SolveOptions::default()
            };
            let result = solve_vct(&next, attacker, &options, cancel.clone());
            *status = match (result.status, result.proof.as_ref()) {
                (VctStatus::Proven, Some(proof)) => ReplyStatus::Lost {
                    before_vcf: before_vcf(proof, &mut FastMap::default()).1,
                },
                (VctStatus::NotFound, _) => ReplyStatus::NotFound,
                _ => *status,
            };
        }
        slice = slice.saturating_mul(4).min(limit);
    }
    report.cancelled = cancel.load(Ordering::Relaxed);
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn open_four(attacker: Stone) -> Position {
        let mut board = Board::new();
        for name in ["H8", "I8", "J8", "K8"] {
            board.play(Coord::parse_label(name).unwrap().index(), attacker.into());
        }
        Position::new(
            board.to_core(),
            attacker.other(),
            renju_core::RuleSpec::Renju,
            renju_core::PlayContext::FreePlay,
        )
    }

    #[test]
    fn recognises_the_opponents_pass_vcf_from_either_side() {
        for attacker in [Stone::Black, Stone::White] {
            let report = search(
                &open_four(attacker),
                Duration::from_secs(5),
                Arc::new(AtomicBool::new(false)),
            );
            assert!(report.threat == PassThreat::Found);
            assert!(!report.replies.is_empty());
            assert!(report
                .replies
                .iter()
                .all(|(_, status)| *status == ReplyStatus::Lost { before_vcf: 0 }));
        }
    }

    #[test]
    fn only_blocking_reply_can_escape_a_one_ended_four() {
        let pos = open_four(Stone::White);
        let mut board = Board::from_core(pos.board());
        board.play(
            Coord::parse_label("G8").unwrap().index(),
            Stone::Black.into(),
        );
        let pos = Position::new(board.to_core(), Stone::Black, pos.rules(), pos.context());
        let report = search(
            &pos,
            Duration::from_secs(5),
            Arc::new(AtomicBool::new(false)),
        );
        assert!(report.threat == PassThreat::Found);
        let escapes: Vec<_> = report
            .replies
            .iter()
            .filter(|(_, s)| *s == ReplyStatus::NotFound)
            .map(|(coord, _)| *coord)
            .collect();
        assert_eq!(escapes, [Coord::parse_label("L8").unwrap()]);
    }

    #[test]
    fn defence_rank_counts_attacks_before_entering_vcf() {
        use crate::vcf::Finish;
        let leaf = OrProof::Vcf(VcfLine {
            moves: vec![5, 6, 7, 8],
            finish: Finish::Five(9),
        });
        let attack = |kind, child| OrProof::Move {
            mv: 1,
            kind,
            replies: AndProof::Replies(vec![(2, child)].into()),
        };
        let pure = attack(ThreatKind::Four, leaf);
        assert_eq!(before_vcf(&pure, &mut FastMap::default()), (true, 0));
        let longer = attack(ThreatKind::Four, attack(ThreatKind::OpenThree, pure));
        assert_eq!(before_vcf(&longer, &mut FastMap::default()), (false, 2));
    }
}
