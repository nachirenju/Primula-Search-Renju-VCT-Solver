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
    StoneBits::new(b).gaps(side)
}

/// 黒・白・空点のビット盤(余白つき)と、両者の「五ができうる点」の候補。
/// 1 手ごとに差分更新する。石を1つ置いて変わる窓は、その石を通るものだけ。
#[derive(Clone, Copy)]
struct StoneBits {
    black: [u64; 4],
    white: [u64; 4],
    empty: [u64; 4],
    /// 「自石4・空1」の5マス窓の空点([黒, 白])。candidates_from と常に一致する
    four_gaps: [[u64; 4]; 2],
}

/// 盤の点の番号 → 余白つきの番号
fn padded(i: usize) -> usize {
    i + i / 15
}

impl StoneBits {
    fn new(b: &CoreBoard) -> Self {
        let mut s = StoneBits { black: [0; 4], white: [0; 4], empty: [0; 4], four_gaps: [[0; 4]; 2] };
        for (i, &cell) in b.cells().iter().enumerate() {
            let p = i + i / 15;
            let word = match cell {
                1 => &mut s.black,
                2 => &mut s.white,
                _ => &mut s.empty,
            };
            word[p / 64] |= 1 << (p % 64);
        }
        s.four_gaps = [candidates_from(s.black, s.empty), candidates_from(s.white, s.empty)];
        s
    }

    fn has_empty(&self, c: Coord) -> bool {
        let p = padded(c.index());
        self.empty[p / 64] >> (p % 64) & 1 != 0
    }

    fn empties(&self) -> u32 {
        self.empty.iter().map(|w| w.count_ones()).sum()
    }

    /// 黒が空点 c に打つとき、c を含み黒と空点だけの5マス窓に、他に黒がいくつあるかの最大(方向ごと)。
    fn black_arms(&self, c: Coord) -> [u32; 4] {
        let p = padded(c.index()) as i32;
        [1i32, 15, 16, 17].map(|step| {
            // c の両側4つずつを下位から並べる。盤の外は余白か範囲外で、黒でも空点でもない
            let (mut black, mut open) = (0u32, 0u32);
            for k in 0..9 {
                let q = p + (k - 4) * step;
                if (0..256).contains(&q) {
                    let (w, bit) = (q as usize / 64, q % 64);
                    let is_black = (self.black[w] >> bit & 1) as u32;
                    black |= is_black << k;
                    open |= (is_black | (self.empty[w] >> bit & 1) as u32) << k;
                }
            }
            (0..5)
                .filter(|&s| open >> s & 31 == 31)
                .map(|s| (black >> s & 31).count_ones())
                .max()
                .unwrap_or(0)
        })
    }

    /// 黒が c に打っても、石の数が足りず五にも禁手にもなりえないか(inspect の説明を参照)。
    fn plain_black(&self, c: Coord) -> bool {
        let arms = self.black_arms(c);
        arms.iter().all(|&n| n < 3) && !Self::may_be_double_three(&arms)
    }

    fn may_be_double_three(arms: &[u32; 4]) -> bool {
        arms.iter().filter(|&&n| n >= 2).count() >= 2
    }

    /// side の石3つと空点2つの5マス窓の、空点の全体。
    fn three_gaps(&self, side: Stone) -> [u64; 4] {
        let own = if side == Stone::Black { self.black } else { self.white };
        let mut out = [0; 4];
        for step in [1, 15, 16, 17] {
            let stones: [[u64; 4]; 5] = std::array::from_fn(|i| shift(own, i * step, true));
            let empty: [[u64; 4]; 5] = std::array::from_fn(|i| shift(self.empty, i * step, true));
            for i in 0..5 {
                for j in i + 1..5 {
                    let starts: [u64; 4] = std::array::from_fn(|w| {
                        (0..5).fold(!0, |acc, k| {
                            acc & if k == i || k == j { empty[k][w] } else { stones[k][w] }
                        })
                    });
                    if starts != [0; 4] {
                        for gap in [i, j] {
                            let points = shift(starts, gap * step, false);
                            for w in 0..4 {
                                out[w] |= points[w];
                            }
                        }
                    }
                }
            }
        }
        out
    }

    fn gaps(&self, side: Stone) -> [u64; 4] {
        self.four_gaps[(side == Stone::White) as usize]
    }

    /// 空点 c に side の石を置いたことにする。
    fn put(&mut self, c: Coord, side: Stone) {
        let i = c.index();
        let p = i + i / 15;
        let bit = 1u64 << (p % 64);
        self.empty[p / 64] &= !bit;
        let own = if side == Stone::Black { &mut self.black } else { &mut self.white };
        own[p / 64] |= bit;
        let own = *own;
        for gaps in &mut self.four_gaps {
            gaps[p / 64] &= !bit;
        }
        // c を通る窓だけを数え直す。盤の外は余白か範囲外で、どちらの石も空点も立っていない。
        let has = |bits: &[u64; 4], q: usize| bits[q / 64] >> (q % 64) & 1 != 0;
        let gaps = &mut self.four_gaps[(side == Stone::White) as usize];
        for step in [1usize, 15, 16, 17] {
            for back in 0..5 {
                let Some(start) = p.checked_sub(back * step) else { break };
                if start + 4 * step >= 256 {
                    continue;
                }
                let (mut stones, mut gap) = (0, None);
                for q in (0..5).map(|i| start + i * step) {
                    if has(&own, q) {
                        stones += 1;
                    } else if gap.is_none() && has(&self.empty, q) {
                        gap = Some(q);
                    } else {
                        break;
                    }
                }
                if let (4, Some(q)) = (stones, gap) {
                    gaps[q / 64] |= 1 << (q % 64);
                }
            }
        }
    }
}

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

/// side が空点 c に打つ手の判定。renju-core の inspect と常に同じ結果を返す。
/// 黒の五・長連・四には「c を含み、白も盤端も無く、他に黒が3つ以上ある5マス窓」が、三には
/// 「同じく他に黒が2つある窓」が必ず要る。前者が無く、後者も1方向以下なら五でも禁手でもないので、
/// renju-core を呼ばずに Continue とする。
fn inspect(b: &CoreBoard, bits: &StoneBits, side: Stone, c: Coord) -> Result<MoveEffect, Error> {
    if side == Stone::Black && bits.has_empty(c) && bits.empties() > 1 && bits.plain_black(c) {
        return Ok(MoveEffect::Continue);
    }
    pos(b, side).inspect(c)
}

fn candidates_from(own: [u64; 4], empty: [u64; 4]) -> [u64; 4] {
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
    winning_points_in(b, side, bits.gaps(side))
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
    replay_vcf_bits(board, StoneBits::new(board), attacker, line)
}

/// 攻め側の手番の局面 B で通った VCF 手順が、B に守備側の石を1つ足しても通るための条件。
///
/// 足す石 c が touch に無ければ、再生で見ることのうち変わりうるのは recheck だけになる:
/// - 手順の手・止め点・終端の点は touch に入っているので、どれも空いたまま。
/// - 攻め側の五の点は、攻め側の石4つと空点1つで決まる。c はその空点ではないので変わらない。
/// - 守備側の五の点が増えるのは、c を含む窓が「守備側3・空2」だったときだけ。その空点は、
///   手順の途中で現れるものも含めて touch に入っている。
/// - 黒の攻め手の禁手と、止め点が黒の禁手で終わる手順の禁手は、離れた石でも変わりうる。
///   その局面を recheck に残し、c を足して renju-core で判定し直す。
/// - 黒の止め手が c のために新しく禁手になるのは、攻め側に有利なだけ。
struct Reuse {
    touch: [u64; 4],
    recheck: Vec<(CoreBoard, Coord, Stone)>,
}

impl Reuse {
    /// b の攻め側の手番で line を再生し、条件を記録する。再生できなければ None。
    fn record(b: &CoreBoard, bits: &StoneBits, attacker: Stone, line: &VcfLine) -> Option<Self> {
        let def = attacker.other();
        // 盤が埋まる引き分けが絡む局面では使わない
        if bits.empties() as usize <= line.moves.len() + 3 {
            return None;
        }
        replay_vcf_bits(b, *bits, attacker, line).ok()?;
        let mut touch = bits.three_gaps(def);
        let mut recheck = Vec::new();
        for p in line.relevant_points().into_iter().map(padded) {
            touch[p / 64] |= 1 << (p % 64);
        }
        let (mut nb, mut nbits) = (b.clone(), *bits);
        for (i, &m) in line.moves.iter().enumerate() {
            let c = coord(m);
            let side = if i % 2 == 0 { attacker } else { def };
            // 白石を足しても黒の五・長連・四は増えない。合法だった手が禁手に変わりうるのは、
            // 達四点の禁手が解けて三三になるときだけなので、三になりうる方向が2つ以上の手だけ見直す
            if side == Stone::Black
                && attacker == Stone::Black
                && StoneBits::may_be_double_three(&nbits.black_arms(c))
            {
                recheck.push((nb.clone(), c, side));
            }
            nb = put(&nb, c, side);
            nbits.put(c, side);
            if i % 2 == 1 {
                let more = nbits.three_gaps(def);
                for w in 0..4 {
                    touch[w] |= more[w];
                }
            }
        }
        if let Finish::ForbiddenStop(s) = line.finish {
            recheck.push((nb, coord(s), def));
        }
        Some(Reuse { touch, recheck })
    }

    /// 守備側が c に打った後も、同じ手順が通るか。false は「分からない」(普通に再生する)。
    fn holds(&self, attacker: Stone, c: Coord) -> bool {
        let p = padded(c.index());
        self.touch[p / 64] >> (p % 64) & 1 == 0
            && self.recheck.iter().all(|(b, at, side)| {
                let got = pos(&put(b, c, attacker.other()), *side).inspect(*at);
                if *side == attacker {
                    got == Ok(MoveEffect::Continue)
                } else {
                    matches!(got, Err(Error::Forbidden(_)))
                }
            })
    }
}

/// replay_vcf の、board のビット盤 bits を計算済みの版。
fn replay_vcf_bits(
    board: &CoreBoard,
    mut bits: StoneBits,
    attacker: Stone,
    line: &VcfLine,
) -> Result<(), String> {
    let def = attacker.other();
    let mut b = board.clone();
    let mut stop = None;
    for (i, &m) in line.moves.iter().enumerate() {
        let c = coord(m);
        if i % 2 == 0 {
            let dw = winning_points_bits(&b, def, &bits);
            if dw.len() > 1 || (dw.len() == 1 && dw[0] != c) {
                return Err(format!("vcf move {i}: defender threat ignored"));
            }
            match inspect(&b, &bits, attacker, c) {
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
            match inspect(&b, &bits, def, c) {
                Ok(MoveEffect::Continue) => {}
                r => return Err(format!("vcf move {i}: defender {r:?}")),
            }
            b = put(&b, c, def);
            bits.put(c, def);
        }
    }
    check_finish(&b, &bits, attacker, &line.finish, line.moves.len() % 2 == 1)
}

/// 終端の検査。`def_to_move` = 直前が攻め側の手。
fn check_finish(
    b: &CoreBoard,
    bits: &StoneBits,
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
            let aw = winning_points_bits(b, attacker, bits);
            if aw.len() < 2 || ps.iter().any(|&p| !aw.contains(&coord(p))) {
                return Err("finish double four: not two winning points".into());
            }
            if !winning_points_bits(b, def, bits).is_empty() {
                return Err("finish double four: defender can win".into());
            }
            Ok(())
        }
        Finish::ForbiddenStop(s) => {
            let c = coord(*s);
            if def != Stone::Black {
                return Err("forbidden stop with white defender".into());
            }
            if winning_points_bits(b, attacker, bits) != vec![c] {
                return Err("forbidden stop: not the unique stop".into());
            }
            if !winning_points_bits(b, def, bits).is_empty() {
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
    /// 脅しの VCF がそのまま通ると分かり、再生を省いた受けの数
    pub reused: u64,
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
            reused: 0,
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
    fn has_vcf(&mut self, b: &CoreBoard, bits: &StoneBits) -> Result<Option<VcfLine>, String> {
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
                replay_vcf_bits(b, *bits, self.attacker, &l).map(|_| Some(l))
            }
            _ => Ok(None),
        };
        self.t_replay += t.elapsed();
        out
    }

    /// 証明に無い受け c への VCF を、b で最も長いものだけ残す(主手順の末尾の表示用)。
    fn keep_longest(&mut self, b: &CoreBoard, c: Coord, line: &VcfLine) {
        let longer = self
            .continuations
            .get(b.cells())
            .is_none_or(|(_, prior)| line.attacker_moves() > prior.attacker_moves());
        if longer {
            self.continuations.insert(*b.cells(), (c, line.clone()));
        }
    }

    pub fn verify(&mut self, b: &CoreBoard, proof: &OrProof) -> Result<(), VerifyError> {
        self.verified.clear();
        self.continuations.clear();
        self.eb = Board::from_core(b);
        let result = self.verify_or(b, &StoneBits::new(b), proof);
        if self.should_abort() {
            return Err(Self::err(b, ABORT_MSG.into()));
        }
        result
    }

    fn verify_or(
        &mut self,
        b: &CoreBoard,
        bits: &StoneBits,
        proof: &OrProof,
    ) -> Result<(), VerifyError> {
        if self.should_abort() {
            return Err(Self::err(b, ABORT_MSG.into()));
        }
        let (a, d) = (self.attacker, self.attacker.other());
        match proof {
            // 相手の四を無視していないかは replay_vcf が各手で調べる。
            // すぐ五を打てるなら、相手の五の点がいくつあっても攻め側の勝ち
            OrProof::Vcf(l) => replay_vcf_bits(b, *bits, a, l).map_err(|e| Self::err(b, e)),
            OrProof::Move { mv, replies, .. } => {
                let c = coord(*mv);
                let dw = winning_points_bits(b, d, bits);
                if dw.len() > 1 {
                    return Err(Self::err(b, "attacker faces two defender fours".into()));
                }
                if dw.len() == 1 && dw[0] != c {
                    return Err(Self::err(
                        b,
                        format!("{}: defender four not blocked", c.label()),
                    ));
                }
                match inspect(b, bits, a, c) {
                    Ok(MoveEffect::Continue) => {}
                    r => {
                        return Err(Self::err(
                            b,
                            format!("{}: illegal attacker move {r:?}", c.label()),
                        ))
                    }
                }
                let nb = put(b, c, a);
                let mut nbits = *bits;
                nbits.put(c, a);
                self.eb.play(*mv, a.into());
                let r = (|| {
                    // §0.1 厳密定義: 攻め側の手はすべて脅し(四、またはパス後VCF)
                    let threat = if let Some(p) = winning_points_bits(&nb, a, &nbits).first() {
                        VcfLine { moves: Vec::new(), finish: Finish::Five(p.index()) }
                    } else {
                        match self.has_vcf(&nb, &nbits) {
                            Ok(Some(line)) => line,
                            Ok(None) => {
                                return Err(Self::err(b, format!("{}: not a threat", c.label())))
                            }
                            Err(e) => return Err(Self::err(&nb, e)),
                        }
                    };
                    self.verify_and(&nb, &nbits, &threat, replies)
                })();
                self.eb.undo();
                r
            }
        }
    }

    fn verify_and(
        &mut self,
        b: &CoreBoard,
        bits: &StoneBits,
        threat: &VcfLine,
        proof: &AndProof,
    ) -> Result<(), VerifyError> {
        if self.should_abort() {
            return Err(Self::err(b, ABORT_MSG.into()));
        }
        let AndProof::Replies(replies) = proof else {
            return self.verify_and_uncached(b, bits, threat, proof);
        };
        let key = (
            std::sync::Arc::as_ptr(replies) as *const () as usize,
            *b.cells(),
        );
        if !self.verified.contains_key(&key) {
            self.verify_and_uncached(b, bits, threat, proof)?;
            self.verified.insert(key, ());
        }
        Ok(())
    }

    fn verify_and_uncached(
        &mut self,
        b: &CoreBoard,
        bits: &StoneBits,
        threat: &VcfLine,
        proof: &AndProof,
    ) -> Result<(), VerifyError> {
        let (a, d) = (self.attacker, self.attacker.other());
        if !winning_points_bits(b, d, bits).is_empty() {
            return Err(Self::err(b, "defender can make five".into()));
        }
        let replies = match proof {
            AndProof::Win(f) => return check_finish(b, bits, a, f, true).map_err(|e| Self::err(b, e)),
            AndProof::Replies(v) => v,
        };
        for &(dd, _) in replies.iter() {
            if inspect(b, bits, d, coord(dd)).is_err() {
                return Err(Self::err(
                    b,
                    format!("{}: illegal defence in proof", coord(dd).label()),
                ));
            }
        }
        // 脅しの VCF(受けずにいれば通る手順)が、どの受けの後もそのまま通るか
        let reuse = Reuse::record(b, bits, a, threat);
        for i in 0..225 {
            let c = coord(i);
            if bits.has_empty(c)
                && reuse.as_ref().is_some_and(|r| r.holds(a, c))
                && !replies.iter().any(|(dd, _)| *dd == i)
            {
                self.reused += 1;
                if replies.is_empty() {
                    self.keep_longest(b, c, threat);
                }
                continue;
            }
            if b.get(c) != Cell::Empty || inspect(b, bits, d, c).is_err() {
                continue; // 占有・黒の禁手は防御側の合法手でない
            }
            if self.should_abort() {
                return Err(Self::err(b, ABORT_MSG.into()));
            }
            let nb = put(b, c, d);
            let mut nbits = *bits;
            nbits.put(c, d);
            self.eb.play(i, d.into());
            let r = if let Some((_, sub)) = replies.iter().find(|(dd, _)| *dd == i) {
                self.verify_or(&nb, &nbits, sub)
            } else {
                match self.has_vcf(&nb, &nbits) {
                    Ok(Some(line)) => {
                        if replies.is_empty() {
                            self.keep_longest(b, c, &line);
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

/// 省略した計算が、省略しない計算と一致することを乱数局面で確かめる。
#[cfg(test)]
mod shortcut_tests {
    use super::*;

    fn next(seed: &mut u64) -> usize {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        (*seed >> 20) as usize
    }

    /// どちらにも五の無い、石が固まった局面。
    fn random_board(seed: &mut u64) -> CoreBoard {
        let (size, stones) = (7 + next(seed) % 5, 14 + next(seed) % 26);
        let (x0, y0) = (next(seed) % (16 - size), next(seed) % (16 - size));
        let mut b = CoreBoard::empty();
        for k in 0..stones {
            let c = coord((y0 + next(seed) % size) * 15 + x0 + next(seed) % size);
            let side = if k % 2 == 0 { Stone::Black } else { Stone::White };
            if pos(&b, side).inspect(c) == Ok(MoveEffect::Continue) {
                b = put(&b, c, side);
            }
        }
        b
    }

    #[test]
    fn four_gaps_and_inspect_match_full_computation() {
        let mut seed = 0x9E37_79B9_7F4A_7C15;
        let mut skipped = 0;
        for _ in 0..400 {
            let mut b = random_board(&mut seed);
            let mut bits = StoneBits::new(&b);
            for k in 0..12 {
                let side = if k % 2 == 0 { Stone::Black } else { Stone::White };
                let c = coord(next(&mut seed) % 225);
                if b.get(c) == Cell::Empty {
                    b = put(&b, c, side);
                    bits.put(c, side);
                }
                let full = StoneBits::new(&b);
                assert_eq!(bits.four_gaps, full.four_gaps);
                assert_eq!((bits.black, bits.white, bits.empty), (full.black, full.white, full.empty));
            }
            for side in [Stone::Black, Stone::White] {
                for c in (0..225).map(coord) {
                    assert_eq!(inspect(&b, &bits, side, c), pos(&b, side).inspect(c));
                    skipped += (side == Stone::Black && bits.has_empty(c) && bits.plain_black(c)) as u32;
                }
            }
        }
        assert!(skipped > 10_000);
    }

    #[test]
    fn reused_threat_line_still_wins_after_the_defence() {
        for attacker in [Stone::Black, Stone::White] {
            let def = attacker.other();
            let mut seed = 0xD1B5_4A32_D192_ED03;
            let mut vcf = Vcf::with_table(16);
            let (mut lines, mut held, mut rechecked, mut forbidden_stops) = (0, 0, 0, 0);
            for _ in 0..1200 {
                let b = random_board(&mut seed);
                let bits = StoneBits::new(&b);
                if !winning_points(&b, def).is_empty() {
                    continue;
                }
                let VcfResult::Found(line) =
                    vcf.search(&mut Board::from_core(&b), attacker.into(), 2000)
                else {
                    continue;
                };
                let Some(reuse) = Reuse::record(&b, &bits, attacker, &line) else { continue };
                lines += 1;
                rechecked += !reuse.recheck.is_empty() as u32;
                forbidden_stops += matches!(line.finish, Finish::ForbiddenStop(_)) as u32;
                for c in (0..225).map(coord).filter(|&c| b.get(c) == Cell::Empty) {
                    if !reuse.holds(attacker, c) {
                        continue;
                    }
                    held += 1;
                    if let Err(e) = replay_vcf(&put(&b, c, def), attacker, &line) {
                        // 黒の止め手が新しく禁手になった(攻め側の勝ちが早まる)場合だけは許す
                        assert!(
                            def == Stone::Black && e.contains("defender Err(Forbidden"),
                            "{} {e} {:?} {:?}",
                            c.label(),
                            line,
                            b.cells()
                        );
                    }
                }
            }
            eprintln!("{attacker:?}: lines {lines} held {held} rechecked {rechecked} forbidden stops {forbidden_stops}");
            assert!(lines > 300 && held > 50_000 && rechecked > 10);
        }
    }
}
