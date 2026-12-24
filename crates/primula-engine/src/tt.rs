//! df-pn 用置換表(§5.5)。キーは局面+手番の64bit Zobrist。残り深さはキーに含めない。
//! ただし手数上限つきの反証は「どの手数(amoves)の時点で得たか」を記録し、
//! それより手数に余裕のある経路(amoves が小さい)では流用しない。
//! 証明は深さに関係なく本物の勝ちなので、いつでも流用する。

pub const INF: u32 = u32::MAX;
/// 未確定の pn/dn の上限(和の飽和, §5.4.5)。
pub const PN_MAX: u32 = 1 << 24;
const UNBOUNDED: u32 = u32::MAX;
/// Entry.am での UNBOUNDED(実際の手数は u16 に収まる: 盤の手数 × 重み)
const UNBOUNDED16: u16 = u16::MAX;

#[inline]
fn am16(am: u32) -> u16 {
    if am == UNBOUNDED {
        UNBOUNDED16
    } else {
        am.min(UNBOUNDED16 as u32 - 1) as u16
    }
}

#[derive(Clone, Copy)]
struct Entry {
    key: u64,
    pn: u32,
    dn: u32,
    work: u32,
    /// 反証を得た時点の攻め側手数(重み付き)。UNBOUNDED16 は深さに依存しない反証。
    am: u16,
    /// 格納した段(retain_proven の世代)。古い段の値は、証明と上限に依存しない反証のほかは空とみなす
    /// (retain_proven で表全体を消して回る代わり。エントリは 24 バイトのまま)
    gen: u16,
}

/// 表に置く形(Entry を詰めた24バイト)。整数の配列なら `vec![[0; 3]; n]` が OS からゼロ済みの領域を
/// そのまま受け取るので、表を作るたびに全体(既定で約100MB)を書き込まずに済む。
type Packed = [u64; 3];

impl Entry {
    #[inline]
    fn unpack(x: &Packed) -> Self {
        Entry {
            key: x[0],
            pn: x[1] as u32,
            dn: (x[1] >> 32) as u32,
            work: x[2] as u32,
            am: (x[2] >> 32) as u16,
            gen: (x[2] >> 48) as u16,
        }
    }
    #[inline]
    fn pack(&self) -> Packed {
        [
            self.key,
            self.pn as u64 | (self.dn as u64) << 32,
            self.work as u64 | (self.am as u64) << 32 | (self.gen as u64) << 48,
        ]
    }
}

/// 世代 gen の段で有効な値か(空でなく、その段の値か、段をまたいで残す値)。
#[inline]
fn live(e: &Entry, gen: u16) -> bool {
    (e.pn | e.dn) != 0 && (e.gen == gen || e.pn == 0 || e.am == UNBOUNDED16)
}

#[inline]
fn is_proven(e: &Entry) -> bool {
    e.pn == 0 && e.dn != 0
}

/// セレクタの1候補に対応する、深さ込みの直近の参照結果。
#[derive(Clone, Copy, Default)]
pub(crate) struct ChildLookup {
    key: u64,
    version: u32,
    am: u32,
    // (0, 0) は参照に失敗したときの値。置換表から有効な値として返ることはない。
    value: (u32, u32),
}

pub struct Tt {
    t: Vec<Packed>,
    versions: Vec<u32>,
    mask: usize,
    pub hits: u64,
    pub stores: u64,
    pub(crate) reused: u64,
    pub(crate) child_probes: u64,
    /// 深い時点の反証を、余裕のある経路で流用しなかった回数
    pub shallower: u64,
    /// 反証の手数を見るか(VCT_NODEPTHTAG で無効, 比較用)
    depth_tags: bool,
    /// 現在の世代(retain_proven ごとに 1 進める)
    gen: u16,
    /// 証明済み(pn == 0, dn != 0)のエントリ数(count_proven 用)
    proven: u64,
}

impl Tt {
    pub fn new(log2: u8) -> Self {
        let n = 1usize << log2;
        Tt {
            t: vec![[0; 3]; n],
            versions: if std::env::var_os("VCT_CHILD_REUSE").is_some() {
                vec![1; n / Self::WAYS]
            } else {
                Vec::new()
            },
            mask: n - 1,
            hits: 0,
            stores: 0,
            reused: 0,
            child_probes: 0,
            shallower: 0,
            depth_tags: std::env::var_os("VCT_NODEPTHTAG").is_none(),
            gen: 0,
            proven: 0,
        }
    }

    const WAYS: usize = 4;

    pub(crate) fn child_reuse_enabled(&self) -> bool {
        !self.versions.is_empty()
    }

    #[inline]
    fn slot(&self, key: u64) -> usize {
        // 4-way: 連続4エントリ
        (key as usize ^ (key >> 32) as usize) & self.mask & !(Self::WAYS - 1)
    }

    /// 深さを問わずに引く(証明済みかどうかの確認用)。
    #[inline]
    pub fn get(&mut self, key: u64) -> Option<(u32, u32)> {
        let s = self.slot(key);
        for x in &self.t[s..s + Self::WAYS] {
            if x[0] != key {
                continue;
            }
            let e = &Entry::unpack(x);
            if live(e, self.gen) {
                self.hits += 1;
                return Some((e.pn, e.dn));
            }
        }
        None
    }

    /// 証明済みとして記録されているか(統計を数えない。get(key) の pn == 0 と同じ判定)。
    #[inline]
    pub(crate) fn is_proven_key(&self, key: u64) -> bool {
        let s = self.slot(key);
        for x in &self.t[s..s + Self::WAYS] {
            if x[0] != key {
                continue;
            }
            let e = &Entry::unpack(x);
            if live(e, self.gen) {
                return e.pn == 0;
            }
        }
        false
    }

    /// 手数 am の経路から引く。より深い時点(手数の余裕が少ない)で得た反証は使わない。
    #[inline]
    pub fn get_at(&mut self, key: u64, am: u32) -> Option<(u32, u32)> {
        let s = self.slot(key);
        self.probe(s, key, am)
    }

    #[inline]
    fn probe(&mut self, s: usize, key: u64, am: u32) -> Option<(u32, u32)> {
        for x in &self.t[s..s + Self::WAYS] {
            if x[0] != key {
                continue;
            }
            let e = &Entry::unpack(x);
            if live(e, self.gen) {
                if self.depth_tags && e.dn == 0 && e.pn != 0 && e.am != UNBOUNDED16 && am < e.am as u32 {
                    self.shallower += 1;
                    return None;
                }
                self.hits += 1;
                return Some((e.pn, e.dn));
            }
        }
        None
    }

    #[inline]
    pub(crate) fn get_child(
        &mut self,
        previous: &mut ChildLookup,
        key: u64,
        am: u32,
    ) -> Option<(u32, u32)> {
        let slot = self.slot(key);
        let version = self.versions[slot / Self::WAYS];
        if version != u32::MAX
            && previous.version == version
            && previous.key == key
            && previous.am == am
        {
            self.reused += 1;
            return (previous.value != (0, 0)).then_some(previous.value);
        }
        self.child_probes += 1;
        let value = self.probe(slot, key, am);
        *previous = ChildLookup {
            key,
            version,
            am,
            value: value.unwrap_or_default(),
        };
        value
    }

    /// 必ず格納する(格納しないと df-pn の親が同じ子を呼び続ける)。
    /// 追い出すのは「空 → 未確定で work 小 → 確定で work 小」の順。
    pub fn store(&mut self, key: u64, pn: u32, dn: u32, work: u32) {
        self.store_at(key, pn, dn, work, 0)
    }

    pub(crate) fn store_unbounded_refutation(&mut self, key: u64, work: u32) {
        self.store_at(key, INF, 0, work, UNBOUNDED);
    }

    pub(crate) fn has_unbounded_refutation(&self, key: u64) -> bool {
        let s = self.slot(key);
        self.t[s..s + Self::WAYS]
            .iter()
            .map(Entry::unpack)
            .any(|e| e.key == key && e.pn == INF && e.dn == 0 && e.am == UNBOUNDED16)
    }

    /// 手数 am の時点で得た値として格納する(反証の流用範囲の判定に使う)。
    pub fn store_at(&mut self, key: u64, pn: u32, dn: u32, work: u32, am: u32) {
        self.stores += 1;
        let s = self.slot(key);
        let gen = self.gen;
        let new = Entry {
            key,
            pn,
            dn,
            work,
            am: am16(am),
            gen,
        };
        for i in s..s + Self::WAYS {
            if self.t[i][0] != key {
                continue;
            }
            let old = Entry::unpack(&self.t[i]);
            if live(&old, gen) {
                if let Some(version) = self.versions.get_mut(s / Self::WAYS) {
                    if (old.pn, old.dn, old.am) != (new.pn, new.dn, new.am) {
                        *version = version.saturating_add(1);
                    }
                }
                self.proven = self.proven + is_proven(&new) as u64 - is_proven(&old) as u64;
                self.t[i] = new.pack();
                return;
            }
        }
        let score = |e: &Entry| -> u64 {
            if !live(e, gen) {
                0
            } else if e.pn == 0 {
                // 証明済みは最後まで残す(証明木の取り出しに使う)
                (1u64 << 34) + e.work as u64
            } else if e.dn == 0 {
                (1u64 << 33) + e.work as u64
            } else {
                1 + e.work as u64
            }
        };
        let victim = (s..s + Self::WAYS)
            .min_by_key(|&i| score(&Entry::unpack(&self.t[i])))
            .unwrap();
        if let Some(version) = self.versions.get_mut(s / Self::WAYS) {
            *version = version.saturating_add(1);
        }
        // 証明済みは古い世代でも有効(空扱いにならない)なので、追い出したときだけ数を減らす
        self.proven = self.proven + is_proven(&new) as u64 
            - is_proven(&Entry::unpack(&self.t[victim])) as u64;
        self.t[victim] = new.pack();
    }

    /// 証明済みと上限に依存しない反証を残す。それ以外は世代を進めて無効にする(表は走査しない)。
    pub fn retain_proven(&mut self) {
        self.hits = 0;
        self.shallower = 0;
        if self.gen == u16::MAX {
            // 世代が一周して古い値が有効に戻らないよう、一周する前に実際に消す
            for x in self.t.iter_mut() {
                let mut e = Entry::unpack(x);
                if e.pn != 0 && e.am != UNBOUNDED16 {
                    *x = [0; 3];
                } else {
                    e.gen = 0;
                    *x = e.pack();
                }
            }
            self.gen = 0;
        }
        self.gen += 1;
        // 子の参照キャッシュ(VCT_CHILD_REUSE)は、どのバケットも変わったものとして読み直させる
        for version in self.versions.iter_mut() {
            *version = version.saturating_add(1);
        }
    }

    pub fn count_proven(&self) -> u64 {
        self.proven
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_unbounded_refutations_survive_deepening() {
        let mut tt = Tt::new(3);
        tt.store_at(1, INF, 0, 1, 0);
        tt.store_unbounded_refutation(4, 1);
        assert_eq!(tt.get_at(4, 0), Some((INF, 0)));
        tt.retain_proven();
        assert_eq!(tt.get_at(1, 8), None);
        assert_eq!(tt.get_at(4, 0), Some((INF, 0)));
    }

    #[test]
    fn generations_keep_proofs_and_count_them() {
        let mut tt = Tt::new(3);
        tt.store(1, 0, INF, 1);
        tt.store_at(2, INF, 0, 1, 3);
        tt.store(3, 5, 6, 1);
        assert_eq!(tt.count_proven(), 1);
        // 世代が一周しても、消えた値は戻らない
        for _ in 0..(u16::MAX as u32 + 3) {
            tt.retain_proven();
        }
        assert_eq!(tt.get(1), Some((0, INF)));
        assert_eq!(tt.get(2), None);
        assert_eq!(tt.get(3), None);
        assert!(tt.is_proven_key(1) && !tt.is_proven_key(3));
        tt.store(3, 7, 8, 1);
        assert_eq!(tt.get(3), Some((7, 8)));
        tt.store(1, 2, 3, 1);
        assert_eq!(tt.count_proven(), 0);
        assert_eq!(tt.get(1), Some((2, 3)));
    }

    #[test]
    fn child_lookup_checks_bucket_changes_and_depth() {
        let mut tt = Tt::new(3);
        tt.versions = vec![1; 2];
        tt.depth_tags = true;
        let mut cached = ChildLookup::default();
        assert_eq!(tt.get_child(&mut cached, 1, 3), None);
        tt.store(4, 1, 2, 0); // different bucket
        assert_eq!(tt.get_child(&mut cached, 1, 3), None);
        assert_eq!(tt.reused, 1);

        tt.store_at(1, INF, 0, 0, 4);
        assert_eq!(tt.get_child(&mut cached, 1, 3), None);
        assert_eq!(tt.get_child(&mut cached, 1, 4), Some((INF, 0)));
        tt.retain_proven();
        assert_eq!(tt.get_child(&mut cached, 1, 4), None);

        tt.store(1, 1, 2, 0);
        assert_eq!(tt.get_child(&mut cached, 1, 4), Some((1, 2)));
        for key in [9, 17, 25, 33] {
            tt.store(key, 0, INF, 1);
        }
        assert_eq!(tt.get_child(&mut cached, 1, 4), None);
    }
}
