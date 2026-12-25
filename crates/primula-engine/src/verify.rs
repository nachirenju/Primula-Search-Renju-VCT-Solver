//! 独立検証器(§7)。証明木を renju-core で再生し、各AND節点で防御側の全合法手を検査する。
//!
//! 合法性・勝敗・禁手は renju-core だけで判定する。「この手の後に攻め側VCFがあるか」の発見には
//! 探索器の VCF を使うが、見つかった手順は必ず renju-core で再生確認する。

use crate::board::Board;
use crate::proof::{AndProof, OrProof};
use crate::vcf::{Finish, Vcf, VcfLine, VcfResult};
use renju_core::{
    Board as CoreBoard, Cell, Coord, Error, MoveEffect, PlayContext, Position, RuleSpec, Stone,
};

#[derive(Clone, Debug)]
pub struct VerifyError {
    pub message: String,
    /// 不合格になった局面(石の配列)。テストケースとして保存する(§7-4)。
    pub cells: Vec<u8>,
}

fn pos(b: &CoreBoard, side: Stone) -> Position {
    Position::new(b.clone(), side, RuleSpec::Renju, PlayContext::FreePlay)
}

fn put(b: &CoreBoard, c: Coord, s: Stone) -> CoreBoard {
    let mut cells = *b.cells();
    cells[c.index()] = match s {
        Stone::Black => 1,
        Stone::White => 2,
    };
    CoreBoard::try_from_cells(&cells).unwrap()
}

fn coord(p: usize) -> Coord {
    Coord::from_index(p).unwrap()
}

/// 盤の全5マス窓(座標の並び)。探索器の表とは独立に、ここで素朴に作る。
#[cfg(test)]
fn windows() -> &'static Vec<[u8; 5]> {
    static W: std::sync::OnceLock<Vec<[u8; 5]>> = std::sync::OnceLock::new();
    W.get_or_init(|| {
        let mut v = Vec::new();
        for (dx, dy) in [(1i32, 0i32), (0, 1), (1, 1), (1, -1)] {
            for y in 0..15i32 {
                for x in 0..15i32 {
                    let (ex, ey) = (x + 4 * dx, y + 4 * dy);
                    if (0..15).contains(&ex) && (0..15).contains(&ey) {
                        let mut w = [0u8; 5];
                        for (k, c) in w.iter_mut().enumerate() {
                            *c = ((y + k as i32 * dy) * 15 + x + k as i32 * dx) as u8;
                        }
                        v.push(w);
                    }
                }
            }
        }
        v
    })
}

/// side が打つと勝つ空点(renju-core の inspect で判定)。
/// 五ができる点は必ず「自石4・空1・相手石なし」の5マス窓の空点なので、その候補だけを inspect する。
#[cfg(test)]
fn winning_points_windows(b: &CoreBoard, side: Stone) -> Vec<Coord> {
    let v = match side {
        Stone::Black => 1u8,
        Stone::White => 2u8,
    };
    let cells = b.cells();
    let mut cand = [false; 225];
    for w in windows() {
        let mut own = 0;
        let mut empty = None;
        let mut bad = false;
        for &q in w {
            match cells[q as usize] {
                0 => {
                    if empty.is_some() {
                        bad = true;
                        break;
                    }
                    empty = Some(q);
                }
                x if x == v => own += 1,
                _ => {
                    bad = true;
                    break;
                }
            }
        }
        if !bad && own == 4 {
            if let Some(q) = empty {
                cand[q as usize] = true;
            }
        }
    }
    let p = pos(b, side);
    (0..225)
        .filter(|&i| cand[i])
        .map(coord)
        .filter(|&c| p.inspect(c) == Ok(MoveEffect::Win { winner: side }))
        .collect()
}

// A padded column keeps horizontal and diagonal windows from wrapping.
fn winning_candidates(b: &CoreBoard, side: Stone) -> [u64; 4] {
    let bits = StoneBits::new(b);
    candidates_from(bits.of(side), bits.empty)
}

/// 黒・白・空点のビット盤(余白つき)。再生中は 1 手ごとに差分更新する。
#[derive(Clone, Copy)]
struct StoneBits {
    black: [u64; 4],
    white: [u64; 4],
    empty: [u64; 4],
}

impl StoneBits {
    fn new(b: &CoreBoard) -> Self {
        let mut s = StoneBits { black: [0; 4], white: [0; 4], empty: [0; 4] };
        for (i, &cell) in b.cells().iter().enumerate() {
            let p = i + i / 15;
            let word = match cell {
                1 => &mut s.black,
                2 => &mut s.white,
                _ => &mut s.empty,
            };
            word[p / 64] |= 1 << (p % 64);
        }
        s
    }

    fn of(&self, side: Stone) -> [u64; 4] {
        if side == Stone::Black { self.black } else { self.white }
    }

    /// 空点 c に side の石を置いたことにする。
    fn put(&mut self, c: Coord, side: Stone) {
        let i = c.index();
        let p = i + i / 15;
        let bit = 1u64 << (p % 64);
        self.empty[p / 64] &= !bit;
        if side == Stone::Black {
            self.black[p / 64] |= bit;
        } else {
            self.white[p / 64] |= bit;
        }
    }
}

fn candidates_from(own: [u64; 4], empty: [u64; 4]) -> [u64; 4] {
    fn shift(bits: [u64; 4], distance: usize, right: bool) -> [u64; 4] {
        let words = distance / 64;
        let offset = distance % 64;
        std::array::from_fn(|i| {
            let Some(j) = (if right {
                i.checked_add(words).filter(|&n| n < 4)
            } else {
                i.checked_sub(words)
            }) else {
                return 0;
            };
            if offset == 0 {
                return bits[j];
            }
            if right {
                (bits[j] >> offset) | (bits.get(j + 1).copied().unwrap_or(0) << (64 - offset))
            } else {
                (bits[j] << offset) | (j.checked_sub(1).map_or(0, |k| bits[k]) >> (64 - offset))
            }
        })
    }

    let mut candidates = [0; 4];
    for step in [1, 15, 16, 17] {
        let stones: [[u64; 4]; 5] = std::array::from_fn(|i| shift(own, i * step, true));
        for gap in 0..5 {
            let mut starts = shift(empty, gap * step, true);
            for (i, stones) in stones.iter().enumerate() {
                if i != gap {
                    for j in 0..4 {
                        starts[j] &= stones[j];
                    }
                }
            }
            let points = shift(starts, gap * step, false);
            for i in 0..4 {
                candidates[i] |= points[i];
            }
        }
    }
    candidates
}

pub fn winning_points(b: &CoreBoard, side: Stone) -> Vec<Coord> {
    winning_points_in(b, side, winning_candidates(b, side))
}

fn winning_points_bits(b: &CoreBoard, side: Stone, bits: &StoneBits) -> Vec<Coord> {
    winning_points_in(b, side, candidates_from(bits.of(side), bits.empty))
}

fn winning_points_in(b: &CoreBoard, side: Stone, candidates: [u64; 4]) -> Vec<Coord> {
    if candidates == [0; 4] {
        return Vec::new();
    }
    let position = pos(b, side);
    crate::board::bits_iter(candidates)
        .map(|p| coord(p - p / 16))
        .filter(|&c| position.inspect(c) == Ok(MoveEffect::Win { winner: side }))
        .collect()
}

#[cfg(test)]
#[test]
fn bitboard_winning_points_match_window_scan() {
    for side in [Stone::Black, Stone::White] {
        let stone = if side == Stone::Black { 1 } else { 2 };
        for window in windows() {
            for gap in window {
                let mut cells = [0; 225];
                for &p in window {
                    if p != *gap {
                        cells[p as usize] = stone;
                    }
                }
                let board = CoreBoard::try_from_cells(&cells).unwrap();
                assert_eq!(
                    winning_points(&board, side),
                    winning_points_windows(&board, side)
                );
            }
        }
    }
}

/// VCF 手順を renju-core だけで再生検査する(§4.3)。
pub fn replay_vcf(board: &CoreBoard, attacker: Stone, line: &VcfLine) -> Result<(), String> {
    let def = attacker.other();
    let mut b = board.clone();
    let mut bits = StoneBits::new(&b);
    let mut stop = None;
    for (i, &m) in line.moves.iter().enumerate() {
        let c = coord(m);
        if i % 2 == 0 {
            let dw = winning_points_bits(&b, def, &bits);
            if dw.len() > 1 || (dw.len() == 1 && dw[0] != c) {
                return Err(format!("vcf move {i}: defender threat ignored"));
            }
            match pos(&b, attacker).inspect(c) {
                Ok(MoveEffect::Continue) => {}
                r => return Err(format!("vcf move {i} {}: {r:?}", c.label())),
            }
            b = put(&b, c, attacker);
            bits.put(c, attacker);
            let aw = winning_points_bits(&b, attacker, &bits);
            let last = i + 1 == line.moves.len();
            if aw.is_empty() || (!last && aw.len() != 1) {
                return Err(format!("vcf move {i} {}: not a four", c.label()));
            }
            stop = aw.first().copied();
        } else {
            if stop != Some(c) {
                return Err(format!("vcf move {i}: defender move is not the stop point"));
            }
            if !winning_points_bits(&b, def, &bits).is_empty() {
                return Err(format!("vcf move {i}: defender could win instead"));
            }
            match pos(&b, def).inspect(c) {
                Ok(MoveEffect::Continue) => {}
                r => return Err(format!("vcf move {i}: defender {r:?}")),
            }
            b = put(&b, c, def);
            bits.put(c, def);
        }
    }
    check_finish(&b, attacker, &line.finish, line.moves.len() % 2 == 1)
}

/// 終端の検査。`def_to_move` = 直前が攻め側の手。
fn check_finish(
    b: &CoreBoard,
    attacker: Stone,
    f: &Finish,
    def_to_move: bool,
) -> Result<(), String> {
    let def = attacker.other();
    match f {
        Finish::Five(p) => {
            if def_to_move {
                return Err("finish five with defender to move".into());
            }
            match pos(b, attacker).inspect(coord(*p)) {
                Ok(MoveEffect::Win { winner }) if winner == attacker => Ok(()),
                r => Err(format!("finish five: {r:?}")),
            }
        }
        Finish::DoubleFour(ps) => {
            let aw = winning_points(b, attacker);
            if aw.len() < 2 || ps.iter().any(|&p| !aw.contains(&coord(p))) {
                return Err("finish double four: not two winning points".into());
            }
            if !winning_points(b, def).is_empty() {
                return Err("finish double four: defender can win".into());
            }
            Ok(())
        }
        Finish::ForbiddenStop(s) => {
            let c = coord(*s);
            if def != Stone::Black {
                return Err("forbidden stop with white defender".into());
            }
            if winning_points(b, attacker) != vec![c] {
                return Err("forbidden stop: not the unique stop".into());
            }
            if !winning_points(b, def).is_empty() {
                return Err("forbidden stop: defender can win".into());
            }
            match pos(b, def).inspect(c) {
                Err(Error::Forbidden(_)) => Ok(()),
                r => Err(format!("forbidden stop: {r:?}")),
            }
        }
    }
}

pub(crate) type Continuations = crate::fasthash::FastMap<[u8; 225], (Coord, VcfLine)>;

pub struct Verifier {
    attacker: Stone,
    vcf: Vcf,
    /// renju-core の盤と同期して持つ探索器の盤(VCF の発見用)
    eb: Board,
    /// 直前に通った VCF 手順(まず再生で試す)
    recent: Vec<VcfLine>,
    budget: u64,
    pub(crate) continuations: Continuations,
    verified: crate::fasthash::FastMap<(usize, [u8; 225]), ()>,
    pub vcf_checks: u64,
    pub t_search: std::time::Duration,
    pub t_replay: std::time::Duration,
    pub replay_moves: u64,
    /// 検証の打ち切り時刻(None なら無制限)
    deadline: Option<std::time::Instant>,
    cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// 時間切れ・中止で検証を打ち切ったか(検証失敗とは区別する)
    pub aborted: bool,
}

pub const ABORT_MSG: &str = "verification aborted (time limit or cancelled)";

impl Verifier {
    /// 検証に時間制限と中止フラグを付ける。
    pub fn with_limits(
        mut self,
        deadline: std::time::Instant,
        cancel: std::sync::Arc<std::sync::atomic::AtomicBool>,
    ) -> Self {
        self.deadline = Some(deadline);
        self.vcf.set_limits(deadline, cancel.clone());
        self.cancel = Some(cancel);
        self
    }

    fn should_abort(&mut self) -> bool {
        if self.aborted {
            return true;
        }
        let over = self
            .deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
            || self
                .cancel
                .as_ref()
                .is_some_and(|c| c.load(std::sync::atomic::Ordering::Relaxed));
        self.aborted = over;
        over
    }

    pub fn new(attacker: Stone, budget: u64) -> Self {
        Verifier {
            deadline: None,
            cancel: None,
            aborted: false,
            attacker,
            vcf: Vcf::with_table(20),
            eb: Board::new(),
            recent: Vec::new(),
            budget,
            continuations: Default::default(),
            verified: Default::default(),
            vcf_checks: 0,
            t_search: Default::default(),
            t_replay: Default::default(),
            replay_moves: 0,
        }
    }

    fn err(b: &CoreBoard, msg: String) -> VerifyError {
        VerifyError {
            message: msg,
            cells: b.cells().to_vec(),
        }
    }

    /// 攻め側の手番で VCF があり、renju-core で再生できるか。
    fn has_vcf(&mut self, b: &CoreBoard) -> Result<Option<VcfLine>, String> {
        self.vcf_checks += 1;
        let t = std::time::Instant::now();
        debug_assert_eq!(self.eb.cells(), b.cells());
        let a: crate::board::Color = self.attacker.into();
        let mut hit = None;
        for l in self.recent.iter() {
            if let Some(t) = self.vcf.follow_line_trace(&mut self.eb, a, l) {
                hit = Some(t);
                break;
            }
        }
        let r = if let Some(t) = hit {
            VcfResult::Found(t)
        } else {
            match self.vcf.search(&mut self.eb, a, self.budget) {
                VcfResult::Found(l) => {
                    if self.recent.len() >= 4 {
                        self.recent.remove(0);
                    }
                    self.recent.push(l.clone());
                    VcfResult::Found(l)
                }
                x => x,
            }
        };
        self.t_search += t.elapsed();
        let t = std::time::Instant::now();
        let out = match r {
            VcfResult::Found(l) => {
                self.replay_moves += l.moves.len() as u64;
                replay_vcf(b, self.attacker, &l).map(|_| Some(l))
            }
            _ => Ok(None),
        };
        self.t_replay += t.elapsed();
        out
    }

    pub fn verify(&mut self, b: &CoreBoard, proof: &OrProof) -> Result<(), VerifyError> {
        self.verified.clear();
        self.continuations.clear();
        self.eb = Board::from_core(b);
        let result = self.verify_or(b, proof);
        if self.should_abort() {
            return Err(Self::err(b, ABORT_MSG.into()));
        }
        result
    }

    fn verify_or(&mut self, b: &CoreBoard, proof: &OrProof) -> Result<(), VerifyError> {
        if self.should_abort() {
            return Err(Self::err(b, ABORT_MSG.into()));
        }
        let (a, d) = (self.attacker, self.attacker.other());
        match proof {
            // 相手の四を無視していないかは replay_vcf が各手で調べる。
            // すぐ五を打てるなら、相手の五の点がいくつあっても攻め側の勝ち
            OrProof::Vcf(l) => replay_vcf(b, a, l).map_err(|e| Self::err(b, e)),
            OrProof::Move { mv, replies, .. } => {
                let c = coord(*mv);
                let dw = winning_points(b, d);
                if dw.len() > 1 {
                    return Err(Self::err(b, "attacker faces two defender fours".into()));
                }
                if dw.len() == 1 && dw[0] != c {
                    return Err(Self::err(
                        b,
                        format!("{}: defender four not blocked", c.label()),
                    ));
                }
                match pos(b, a).inspect(c) {
                    Ok(MoveEffect::Continue) => {}
                    r => {
                        return Err(Self::err(
                            b,
                            format!("{}: illegal attacker move {r:?}", c.label()),
                        ))
                    }
                }
                let nb = put(b, c, a);
                self.eb.play(*mv, a.into());
                let r = (|| {
                    // §0.1 厳密定義: 攻め側の手はすべて脅し(四、またはパス後VCF)
                    if winning_points(&nb, a).is_empty() {
                        match self.has_vcf(&nb) {
                            Ok(Some(_)) => {}
                            Ok(None) => {
                                return Err(Self::err(b, format!("{}: not a threat", c.label())))
                            }
                            Err(e) => return Err(Self::err(&nb, e)),
                        }
                    }
                    self.verify_and(&nb, replies)
                })();
                self.eb.undo();
                r
            }
        }
    }

    fn verify_and(&mut self, b: &CoreBoard, proof: &AndProof) -> Result<(), VerifyError> {
        if self.should_abort() {
            return Err(Self::err(b, ABORT_MSG.into()));
        }
        let AndProof::Replies(replies) = proof else {
            return self.verify_and_uncached(b, proof);
        };
        let key = (
            std::sync::Arc::as_ptr(replies) as *const () as usize,
            *b.cells(),
        );
        if !self.verified.contains_key(&key) {
            self.verify_and_uncached(b, proof)?;
            self.verified.insert(key, ());
        }
        Ok(())
    }

    fn verify_and_uncached(&mut self, b: &CoreBoard, proof: &AndProof) -> Result<(), VerifyError> {
        let (a, d) = (self.attacker, self.attacker.other());
        if !winning_points(b, d).is_empty() {
            return Err(Self::err(b, "defender can make five".into()));
        }
        let replies = match proof {
            AndProof::Win(f) => return check_finish(b, a, f, true).map_err(|e| Self::err(b, e)),
            AndProof::Replies(v) => v,
        };
        let dp = pos(b, d);
        for &(dd, _) in replies.iter() {
            if dp.inspect(coord(dd)).is_err() {
                return Err(Self::err(
                    b,
                    format!("{}: illegal defence in proof", coord(dd).label()),
                ));
            }
        }
        for i in 0..225 {
            let c = coord(i);
            if b.get(c) != Cell::Empty || dp.inspect(c).is_err() {
                continue; // 占有・黒の禁手は防御側の合法手でない
            }
            if self.should_abort() {
                return Err(Self::err(b, ABORT_MSG.into()));
            }
            let nb = put(b, c, d);
            self.eb.play(i, d.into());
            let r = if let Some((_, sub)) = replies.iter().find(|(dd, _)| *dd == i) {
                self.verify_or(&nb, sub)
            } else {
                match self.has_vcf(&nb) {
                    Ok(Some(line)) => {
                        if replies.is_empty()
                            && self.continuations.get(b.cells()).is_none_or(|(_, prior)| {
                                line.attacker_moves() > prior.attacker_moves()
                            })
                        {
                            self.continuations.insert(*b.cells(), (c, line));
                        }
                        Ok(())
                    }
                    Ok(None) => Err(Self::err(
                        b,
                        format!("defence {} is not refuted (missing from proof)", c.label()),
                    )),
                    Err(e) => Err(Self::err(&nb, e)),
                }
            };
            self.eb.undo();
            r?;
        }
        Ok(())
    }
}
