//! VCF だけを読むときの探索。`vcf::Vcf::search` / `shortest` と同じ規則・同じ手順を、
//! 関連領域(VCT 用)を計算せず、複数スレッドで求める。
//!
//! - 「この手数では VCF なし」の表を全スレッドで共有する。
//! - ほかのスレッドが読んでいる局面は後回しにして、別の手から読む。
//! - 後回しにした手も必ず確かめ、順番が最も早い VCF を返す。答えはスレッド数で変わらない。

use crate::board::{bits_iter, cell_of, Board, Color};
use crate::forbidden::ForbiddenCache;
use crate::geom::xy;
use crate::pattern::{flags4, FOUR, THREE};
use crate::vcf::{five_points_all, four_stops, Finish, VcfLine, VcfResult};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::Instant;

/// 手数の制限なし。失敗表では「手数によらず VCF なし」。
const UNLIMITED: u8 = u8::MAX;
/// 段階ごとの (表の大きさ 2^n 組, 1スレッドが読む節点数)。第1段は1スレッドだけで読む。
/// すぐ終わる局面で、大きな表とスレッドの準備に時間をかけないため。
/// テストでは第1段を短くして、複数スレッドの部分を小さな局面でも通す。
const STAGES: [(u32, u64); 3] = [(12, if cfg!(test) { 20 } else { 20_000 }), (18, 300_000), (20, u64::MAX)];
const BUSY_SLOTS: usize = 1 << 12;
const WAYS: usize = 4;

/// 失敗表。1項目は [キー ^ 値, 値]。書き込みが混ざった項目はキーが合わず無視される。
struct FailTable {
    slots: Vec<[AtomicU64; 2]>,
    mask: usize,
}

impl FailTable {
    fn new(bits: u32) -> Self {
        let len = WAYS << bits;
        FailTable {
            slots: (0..len).map(|_| Default::default()).collect(),
            mask: (1 << bits) - 1,
        }
    }

    fn bucket(&self, key: u64) -> &[[AtomicU64; 2]] {
        let i = (key ^ (key >> 29)) as usize & self.mask;
        &self.slots[i * WAYS..(i + 1) * WAYS]
    }

    /// この局面から VCF がないと分かっている攻めの手数(不明なら 0)。
    fn get(&self, key: u64) -> u8 {
        for [k, v] in self.bucket(key) {
            let value = v.load(Relaxed);
            if k.load(Relaxed) ^ value == key {
                return value as u8;
            }
        }
        0
    }

    /// 場所が足りなければ、読むのに手間のかからなかった局面から捨てる。
    fn insert(&self, key: u64, left: u8, nodes: u64) {
        let mut value = u64::from(left) | u64::from(64 - nodes.leading_zeros()) << 8;
        let mut target = &self.bucket(key)[0];
        let mut least = u64::MAX;
        for slot in self.bucket(key) {
            let old = slot[1].load(Relaxed);
            if slot[0].load(Relaxed) ^ old == key {
                value = u64::from(left.max(old as u8)) | (value >> 8).max(old >> 8) << 8;
                target = slot;
                break;
            }
            if old >> 8 < least {
                least = old >> 8;
                target = slot;
            }
        }
        target[1].store(value, Relaxed);
        target[0].store(key ^ value, Relaxed);
    }
}

struct Shared<'a> {
    fails: FailTable,
    busy: Option<Vec<AtomicU64>>,
    deadline: Instant,
    cancel: &'a AtomicBool,
    done: AtomicBool,
}

impl Shared<'_> {
    fn interrupted(&self) -> bool {
        self.cancel.load(Relaxed) || Instant::now() >= self.deadline
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Win,
    /// true なら手数によらず VCF なし。
    Fail(bool),
    Abort,
}

struct Worker<'a> {
    b: Board,
    att: Color,
    shared: &'a Shared<'a>,
    forbidden: ForbiddenCache,
    /// 見つけた手順(逆順)と終端。
    path: Vec<usize>,
    finish: Option<Finish>,
    /// 候補手の置き場(再帰の各段が末尾に積む)。
    moves: Vec<u8>,
    nodes: u64,
    node_limit: u64,
    stopped: bool,
}

impl Worker<'_> {
    /// 四の手を `Vcf::four_moves` と同じ順に積む。黒の禁手は、打つ番になってから調べる。
    fn push_fours(&mut self) {
        let (b, att) = (&self.b, self.att);
        let last = b.history().iter().rev().copied().find(|&p| b.get(p as usize) == cell_of(att));
        let mut scored = [(0i32, 0u8); 225];
        let mut len = 0;
        for p in bits_iter(b.four_bits(att)) {
            let mut score = 0;
            for f in flags4(b, p, att) {
                if f & FOUR != 0 {
                    score += 100;
                } else if f & THREE != 0 {
                    score += 40;
                }
            }
            if let Some(last) = last {
                let ((x, y), (lx, ly)) = (xy(p), xy(last as usize));
                score -= (lx - x).abs().max((ly - y).abs());
            }
            scored[len] = (-score, p as u8);
            len += 1;
        }
        scored[..len].sort_unstable();
        self.moves.extend(scored[..len].iter().map(|&(_, p)| p));
    }

    /// 攻め側の手番。攻め側に五の点はない。`dfives` は防御側の五の点。
    fn attack(&mut self, dfives: &[usize], left: u8) -> Outcome {
        self.nodes += 1;
        if self.nodes & 63 == 0 {
            self.stopped |= self.nodes >= self.node_limit
                || self.shared.done.load(Relaxed)
                || self.shared.interrupted();
        }
        if self.stopped {
            return Outcome::Abort;
        }
        let key = self.b.key(self.att);
        let known = self.shared.fails.get(key);
        if known >= left {
            return Outcome::Fail(known == UNLIMITED);
        }
        let first_node = self.nodes;
        let base = self.moves.len();
        match dfives {
            [] => self.push_fours(),
            // 防御側の四を止める手しか打てない。それ自体が四である必要がある
            [p] if flags4(&self.b, *p, self.att).iter().any(|&f| f & FOUR != 0) => {
                self.moves.push(*p as u8)
            }
            _ => {}
        }
        let outcome = self.try_moves(base, left);
        self.moves.truncate(base);
        if let Outcome::Fail(forever) = outcome {
            let left = if forever { UNLIMITED } else { left };
            self.shared.fails.insert(key, left, self.nodes - first_node + 1);
        }
        outcome
    }

    fn try_moves(&mut self, base: usize, left: u8) -> Outcome {
        let end = self.moves.len();
        let mut deferred = base;
        let mut forever = true;
        let mut won = false;
        for i in base..end {
            let m = self.moves[i];
            match self.try_move(m as usize, left, true) {
                None => {
                    self.moves[deferred] = m;
                    deferred += 1;
                }
                Some(Outcome::Win) => {
                    won = true;
                    break;
                }
                Some(Outcome::Fail(f)) => forever &= f,
                Some(Outcome::Abort) => return Outcome::Abort,
            }
        }
        // 後回しにした手は、見つけた手より順番が早い。先に VCF があればそちらを答えにする。
        let found = (std::mem::take(&mut self.path), self.finish.take());
        for i in base..deferred {
            match self.try_move(self.moves[i] as usize, left, false) {
                Some(Outcome::Fail(f)) => forever &= f,
                Some(outcome) => return outcome,
                None => unreachable!("deferred twice"),
            }
        }
        (self.path, self.finish) = found;
        if won {
            Outcome::Win
        } else {
            Outcome::Fail(forever)
        }
    }

    /// 四 m を試す。ほかのスレッドが読んでいる手は `may_defer` のとき None を返して後に回す。
    fn try_move(&mut self, m: usize, left: u8, may_defer: bool) -> Option<Outcome> {
        let (att, def) = (self.att, self.att.opp());
        if att == Color::Black && self.forbidden.is_forbidden(&self.b, m) {
            return Some(Outcome::Fail(true));
        }
        let mut stops = Vec::with_capacity(4);
        four_stops(&self.b, m, att, &mut stops);
        let s = match stops[..] {
            [] => return Some(Outcome::Fail(true)),
            [s] => s,
            _ => return Some(self.win(m, Finish::DoubleFour(stops))),
        };
        // 五の点は m を置いて防いだ後なので、止める手が防御側の五になることはない。
        let child = self.b.key(att) ^ Board::zobrist_stone(att, m) ^ Board::zobrist_stone(def, s);
        let child_left = if left == UNLIMITED { left } else { left - 1 };
        if def == Color::White {
            let known = self.shared.fails.get(child);
            if known >= child_left {
                return Some(Outcome::Fail(known == UNLIMITED));
            }
        }
        let mut busy = None;
        if let Some(slots) = &self.shared.busy {
            let slot = &slots[(child ^ (child >> 29)) as usize & (BUSY_SLOTS - 1)];
            if may_defer && slot.load(Relaxed) == child {
                return None;
            }
            slot.store(child, Relaxed);
            busy = Some(slot);
        }
        self.b.play(m, att);
        let outcome = if def == Color::Black && self.forbidden.is_forbidden(&self.b, s) {
            self.win(m, Finish::ForbiddenStop(s))
        } else if child_left == 0 {
            Outcome::Fail(self.shared.fails.get(child) == UNLIMITED)
        } else {
            self.b.play(s, def);
            let mut dfives = Vec::with_capacity(4);
            self.b.five_points_near(s, def, &mut dfives);
            let outcome = self.attack(&dfives, child_left);
            self.b.undo();
            if outcome == Outcome::Win {
                self.path.extend([s, m]);
            }
            outcome
        };
        self.b.undo();
        if let Some(slot) = busy {
            slot.store(0, Relaxed);
        }
        Some(outcome)
    }

    fn win(&mut self, m: usize, finish: Finish) -> Outcome {
        self.path.clear();
        self.path.push(m);
        self.finish = Some(finish);
        Outcome::Win
    }
}

/// 1局面の VCF を読む。失敗表は `search` と `shortest` で引き継ぐ。
pub(crate) struct VcfSearch<'a> {
    b: Board,
    att: Color,
    threads: usize,
    shared: Shared<'a>,
    stage: usize,
    nodes: u64,
}

impl<'a> VcfSearch<'a> {
    pub(crate) fn new(
        b: &Board,
        att: Color,
        deadline: Instant,
        cancel: &'a AtomicBool,
        threads: usize,
    ) -> Self {
        VcfSearch {
            b: b.clone(),
            att,
            threads: threads.max(1),
            shared: Shared {
                fails: FailTable::new(STAGES[0].0),
                busy: None,
                deadline,
                cancel,
                done: AtomicBool::new(false),
            },
            stage: 0,
            nodes: 0,
        }
    }

    /// 手数を制限せずに探す。
    pub(crate) fn search(&mut self) -> VcfResult {
        self.run(UNLIMITED).0
    }

    /// 攻め側の手数が最も少ない VCF を `max_moves` 手まで探す。
    pub(crate) fn shortest(&mut self, max_moves: usize) -> VcfResult {
        for left in 1..=max_moves.min(usize::from(UNLIMITED) - 1) {
            match self.run(left as u8) {
                (VcfResult::NotFound, false) => {}
                (result, _) => return result,
            }
        }
        VcfResult::NotFound
    }

    /// 戻り値の bool は、VCF なしが手数によらないか。
    fn run(&mut self, left: u8) -> (VcfResult, bool) {
        if let Some(p) = five_points_all(&self.b, self.att).first() {
            let line = VcfLine { moves: vec![], finish: Finish::Five(*p) };
            return (VcfResult::Found(line), false);
        }
        let dfives = five_points_all(&self.b, self.att.opp());
        loop {
            if self.shared.interrupted() {
                return (VcfResult::Unknown, false);
            }
            let threads = if self.stage == 0 { 1 } else { self.threads };
            let node_limit = STAGES[self.stage].1.saturating_sub(self.nodes);
            self.shared.done.store(false, Relaxed);
            let shared = &self.shared;
            let answer = Mutex::new(None);
            let most_nodes = AtomicU64::new(0);
            let work = |b: Board| {
                let mut worker = Worker {
                    b,
                    att: self.att,
                    shared,
                    forbidden: ForbiddenCache::new(),
                    path: Vec::new(),
                    finish: None,
                    moves: Vec::new(),
                    nodes: 0,
                    node_limit,
                    stopped: false,
                };
                let outcome = worker.attack(&dfives, left);
                most_nodes.fetch_max(worker.nodes, Relaxed);
                if outcome != Outcome::Abort {
                    shared.done.store(true, Relaxed);
                    let mut answer = answer.lock().unwrap();
                    answer.get_or_insert((outcome, worker.path, worker.finish));
                }
            };
            std::thread::scope(|scope| {
                for _ in 1..threads {
                    let (work, b) = (&work, self.b.clone());
                    scope.spawn(move || work(b));
                }
                work(self.b.clone());
            });
            self.nodes += most_nodes.into_inner();
            match answer.into_inner().unwrap() {
                Some((Outcome::Win, mut moves, finish)) => {
                    moves.reverse();
                    let finish = finish.expect("finish set on success");
                    return (VcfResult::Found(VcfLine { moves, finish }), false);
                }
                Some((outcome, ..)) => {
                    return (VcfResult::NotFound, outcome == Outcome::Fail(true));
                }
                None if self.shared.interrupted() => return (VcfResult::Unknown, false),
                None => {}
            }
            self.stage = (self.stage + 1).min(STAGES.len() - 1);
            self.nodes = 0;
            self.shared.fails = FailTable::new(STAGES[self.stage].0);
            if self.threads > 1 {
                self.shared.busy = Some((0..BUSY_SLOTS).map(|_| AtomicU64::new(0)).collect());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vcf::Vcf;
    use std::time::Duration;

    /// 五の点も黒の禁手もない、石の混み合った局面。
    fn random_board(seed: &mut u64, stones: usize) -> Board {
        let mut b = Board::from_core(&renju_core::Board::empty());
        let mut forbidden = ForbiddenCache::new();
        let mut color = Color::Black;
        for _ in 0..1_000 {
            if b.history().len() == stones {
                break;
            }
            *seed ^= *seed << 13;
            *seed ^= *seed >> 7;
            *seed ^= *seed << 17;
            let p = (3 + *seed % 9) as usize * 15 + (3 + (*seed >> 32) % 9) as usize;
            if b.get(p) != 0 || color == Color::Black && forbidden.is_forbidden(&b, p) {
                continue;
            }
            b.play(p, color);
            if five_points_all(&b, color).is_empty() {
                color = color.opp();
            } else {
                b.undo();
            }
        }
        b
    }

    #[test]
    fn same_answers_as_vcf_with_any_thread_count() {
        let cancel = AtomicBool::new(false);
        let deadline = Instant::now() + Duration::from_secs(600);
        let mut seed = 0x9e37_79b9_7f4a_7c15;
        let (mut found, mut staged) = (0, 0);
        for round in 0..400 {
            let mut b = random_board(&mut seed, 24 + round % 30);
            for att in [Color::Black, Color::White] {
                let any = Vcf::new().search(&mut b, att, u64::MAX);
                let best = Vcf::new().shortest(&mut b, att, u64::MAX, 40);
                for threads in [1, 4] {
                    let mut s = VcfSearch::new(&b, att, deadline, &cancel, threads);
                    assert_eq!(s.search(), any);
                    assert_eq!(s.shortest(40), best);
                    staged += usize::from(s.stage > 0);
                }
                if let VcfResult::Found(line) = &best {
                    crate::verify::replay_vcf(&b.to_core(), att.into(), line).unwrap();
                    found += 1;
                }
            }
        }
        assert!(found > 50 && staged > 20, "found={found} staged={staged}");
    }

    #[test]
    fn cancel_and_deadline_stop_the_search() {
        let b = random_board(&mut 7, 30);
        let now = Instant::now();
        let later = now + Duration::from_secs(600);
        for (deadline, cancelled) in [(now, false), (later, true)] {
            let cancel = AtomicBool::new(cancelled);
            let mut s = VcfSearch::new(&b, Color::Black, deadline, &cancel, 4);
            assert_eq!(s.search(), VcfResult::Unknown);
            assert_eq!(s.shortest(40), VcfResult::Unknown);
        }
    }
}
