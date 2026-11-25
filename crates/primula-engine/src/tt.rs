//! df-pn 用置換表(§5.5)。キーは局面+手番の64bit Zobrist。残り深さはキーに含めない。
//! ただし手数上限つきの反証は「どの手数(amoves)の時点で得たか」を記録し、
//! それより手数に余裕のある経路(amoves が小さい)では流用しない。
//! 証明は深さに関係なく本物の勝ちなので、いつでも流用する。

pub const INF: u32 = u32::MAX;
/// 未確定の pn/dn の上限(和の飽和, §5.4.5)。
pub const PN_MAX: u32 = 1 << 24;
const UNBOUNDED: u32 = u32::MAX;

#[derive(Clone, Copy, Default)]
struct Entry {
    key: u64,
    pn: u32,
    dn: u32,
    work: u32,
    /// 反証を得た時点の攻め側手数(重み付き)。UNBOUNDED は深さに依存しない反証。
    am: u32,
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
    t: Vec<Entry>,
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
}

impl Tt {
    pub fn new(log2: u8) -> Self {
        let n = 1usize << log2;
        Tt {
            t: vec![Entry::default(); n],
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
        for e in &self.t[s..s + Self::WAYS] {
            if e.key == key && (e.pn | e.dn) != 0 {
                self.hits += 1;
                return Some((e.pn, e.dn));
            }
        }
        None
    }

    /// 手数 am の経路から引く。より深い時点(手数の余裕が少ない)で得た反証は使わない。
    #[inline]
    pub fn get_at(&mut self, key: u64, am: u32) -> Option<(u32, u32)> {
        let s = self.slot(key);
        self.probe(s, key, am)
    }

    #[inline]
    fn probe(&mut self, s: usize, key: u64, am: u32) -> Option<(u32, u32)> {
        for e in &self.t[s..s + Self::WAYS] {
            if e.key == key && (e.pn | e.dn) != 0 {
                if self.depth_tags && e.dn == 0 && e.pn != 0 && e.am != UNBOUNDED && am < e.am {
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
            .any(|e| e.key == key && e.pn == INF && e.dn == 0 && e.am == UNBOUNDED)
    }

    /// 手数 am の時点で得た値として格納する(反証の流用範囲の判定に使う)。
    pub fn store_at(&mut self, key: u64, pn: u32, dn: u32, work: u32, am: u32) {
        self.stores += 1;
        let s = self.slot(key);
        for i in s..s + Self::WAYS {
            if self.t[i].key == key {
                let old = &mut self.t[i];
                if let Some(version) = self.versions.get_mut(s / Self::WAYS) {
                    if (old.pn, old.dn, old.am) != (pn, dn, am) {
                        *version = version.saturating_add(1);
                    }
                }
                *old = Entry {
                    key,
                    pn,
                    dn,
                    work,
                    am,
                };
                return;
            }
        }
        let score = |e: &Entry| -> u64 {
            if e.pn == 0 && e.dn == 0 {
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
            .min_by_key(|&i| score(&self.t[i]))
            .unwrap();
        if let Some(version) = self.versions.get_mut(s / Self::WAYS) {
            *version = version.saturating_add(1);
        }
        self.t[victim] = Entry {
            key,
            pn,
            dn,
            work,
            am,
        };
    }

    /// 証明済みと上限に依存しない反証を残す。
    pub fn retain_proven(&mut self) {
        self.hits = 0;
        self.shallower = 0;
        for (i, e) in self.t.iter_mut().enumerate() {
            if e.pn != 0 && e.am != UNBOUNDED {
                *e = Entry::default();
                if let Some(version) = self.versions.get_mut(i / Self::WAYS) {
                    *version = version.saturating_add(1);
                }
            }
        }
    }

    pub fn count_proven(&self) -> u64 {
        self.t.iter().filter(|e| e.pn == 0 && e.dn != 0).count() as u64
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
