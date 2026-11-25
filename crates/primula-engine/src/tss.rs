//! 脅威空間探索(threat-space search, TSS)による候補手順の生成。
//!
//! Allis らの論文(1993)の考え方を独自に実装したもの。他エンジンのコードは参照していない。
//! 攻め側だけが手を選び、防御側は「本物の受けをすべて同時に置く」(全受けの同時処理)と仮定して、
//! 脅しの連続で VCF に到達できる手順を探す。
//!
//! これは証明ではない。連珠では、受けの石を同時に置くと黒の三三が解消するなど、
//! 実戦と違う盤面になりうる。見つけた手順は、初手の限定と並べ替えの手がかりとして
//! df-pn+(証明と検証)に渡す(lib.rs の Strategy::Tss)。見つからない局面も通常の探索に残す。

use crate::board::{Board, Color};
use crate::dfpn::{defence_superset_of, static_score};
use crate::fasthash::FastMap;
use crate::threat::{candidates, classify, Classified, ThreatKind};
use crate::vcf::{five_points_all, makes_five, Vcf, VcfLine, VcfResult};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct TssOptions {
    /// 脅しの手数(VCF の前まで)の最大値。反復深化で 1 から広げる。
    pub max_depth: u32,
    /// 受けがこれより多い脅しは使わない(全受けを置くと攻め側が弱くなりすぎるため)。
    pub max_defs: usize,
    /// 各局面で分類する候補の数(有望な順)。
    pub width: usize,
    pub threat_budget: u64,
    pub defence_budget: u64,
    pub vcf_budget: u64,
    pub time_limit: Duration,
}

impl Default for TssOptions {
    fn default() -> Self {
        TssOptions {
            max_depth: 8,
            max_defs: 4,
            width: 16,
            threat_budget: 300,
            defence_budget: 200,
            vcf_budget: 3_000,
            time_limit: Duration::from_secs(5),
        }
    }
}

/// 見つけた手順。
#[derive(Clone, Debug)]
pub struct TssResult {
    /// 攻め側の脅し(と、防御側の四を止める手)。防御側の手は含まない(全受けを同時に置いたため)。
    pub moves: Vec<(usize, Option<ThreatKind>)>,
    /// 最後の VCF 手順(全受けを置いた盤面でのもの)。
    pub vcf: VcfLine,
    pub nodes: u64,
    pub elapsed: Duration,
}

impl TssResult {
    /// 手順に出てくる攻め側の手(並べ替えの手がかり用)。
    pub fn attacker_moves(&self) -> Vec<usize> {
        let mut v: Vec<usize> = self.moves.iter().map(|m| m.0).collect();
        v.extend(self.vcf.moves.iter().step_by(2));
        v
    }
    /// 重み付き手数(四=1、他=2)の見積もり。df-pn+ の開始上限に使う。
    pub fn weighted_len(&self) -> u32 {
        let t: u32 = self
            .moves
            .iter()
            .map(|m| match m.1 {
                Some(ThreatKind::Four) => 1,
                Some(_) => 2,
                None => 0, // 相手の四を止める手
            })
            .sum();
        t + self.vcf.attacker_moves() as u32
    }
}

struct Search<'a> {
    att: Color,
    vcf: Vcf,
    opt: &'a TssOptions,
    start: Instant,
    stop: &'a AtomicBool,
    nodes: u64,
    aborted: bool,
    /// 局面 → 読み切って見つからなかった深さ
    fail: FastMap<u64, u32>,
}

type Found = (Vec<(usize, Option<ThreatKind>)>, VcfLine);

impl Search<'_> {
    fn legal(&mut self, b: &Board, p: usize, c: Color) -> bool {
        b.is_empty(p) && !(c == Color::Black && self.vcf.forbidden.is_forbidden(b, p))
    }

    fn search(&mut self, b: &mut Board, depth: u32) -> Option<Found> {
        self.nodes += 1;
        if self.nodes & 15 == 0
            && (self.stop.load(Ordering::Relaxed) || self.start.elapsed() >= self.opt.time_limit)
        {
            self.aborted = true;
        }
        if self.aborted {
            return None;
        }
        let a = self.att;
        let d = a.opp();
        if let VcfResult::Found(l) = self.vcf.search(b, a, self.opt.vcf_budget) {
            return Some((vec![], l));
        }
        if depth == 0 {
            return None;
        }
        let key = b.key(a);
        if self.fail.get(&key).is_some_and(|&f| f >= depth) {
            return None;
        }
        // 防御側の四(全受けを置いてできたものを含む): 攻め側は止めるしかない(手数は数えない)
        let dfives = five_points_all(b, d);
        if !dfives.is_empty() {
            let r = if dfives.len() == 1 && self.legal(b, dfives[0], a) {
                let s = dfives[0];
                b.play(s, a);
                let r = self.search(b, depth);
                b.undo();
                r.map(|(mut mv, l)| {
                    mv.insert(0, (s, None));
                    (mv, l)
                })
            } else {
                None
            };
            if r.is_none() && !self.aborted {
                self.fail.insert(key, depth);
            }
            return r;
        }
        let mut cands: Vec<(i32, usize)> = candidates(b, a)
            .into_iter()
            .map(|m| (static_score(b, m, a), m))
            .collect();
        cands.sort_unstable_by(|x, y| y.0.cmp(&x.0).then(x.1.cmp(&y.1)));
        cands.truncate(self.opt.width);
        for (_, m) in cands {
            if self.aborted {
                return None;
            }
            let cl = classify(b, a, m, &mut self.vcf, self.opt.threat_budget);
            let Classified::Threat(kind, line) = cl else {
                continue;
            };
            if !self.legal(b, m, a) {
                continue;
            }
            b.play(m, a);
            // 本物の受け
            let defs: Vec<usize> = match (&kind, line) {
                (ThreatKind::Four, _) => five_points_all(b, a),
                (_, Some(line)) => {
                    let sup = defence_superset_of(b, a, &line);
                    let mut real = Vec::new();
                    for p in sup {
                        if !self.legal(b, p, d) {
                            continue;
                        }
                        b.play(p, d);
                        let refuted = self.vcf.follow_line(b, a, &line)
                            || self.vcf.search(b, a, self.opt.defence_budget).is_found();
                        b.undo();
                        if !refuted {
                            real.push(p);
                            if real.len() > self.opt.max_defs {
                                break;
                            }
                        }
                    }
                    real
                }
                _ => {
                    b.undo();
                    continue;
                }
            };
            if defs.len() > self.opt.max_defs {
                b.undo();
                continue;
            }
            // 受けで防御側が五を作れるなら、この脅しは成り立たない
            if defs.iter().any(|&p| makes_five(b, p, d)) {
                b.undo();
                continue;
            }
            // 全受けを同時に置く
            let mut placed = 0;
            for &p in &defs {
                if self.legal(b, p, d) {
                    b.play(p, d);
                    placed += 1;
                }
            }
            let r = self.search(b, depth - 1);
            for _ in 0..placed {
                b.undo();
            }
            b.undo();
            if let Some((mut mv, l)) = r {
                mv.insert(0, (m, Some(kind)));
                return Some((mv, l));
            }
        }
        if !self.aborted {
            self.fail.insert(key, depth);
        }
        None
    }
}

/// 攻め側 att の脅威空間探索。見つかれば候補手順を返す(証明ではない)。
pub fn tss(b: &mut Board, att: Color, opt: &TssOptions, stop: &AtomicBool) -> Option<TssResult> {
    let mut s = Search {
        att,
        vcf: Vcf::new(),
        opt,
        start: Instant::now(),
        stop,
        nodes: 0,
        aborted: false,
        fail: FastMap::default(),
    };
    for depth in 1..=opt.max_depth {
        if let Some((moves, vcf)) = s.search(b, depth) {
            if moves.is_empty() {
                return None; // 最初から VCF がある(TSS の出番ではない)
            }
            return Some(TssResult {
                moves,
                vcf,
                nodes: s.nodes,
                elapsed: s.start.elapsed(),
            });
        }
        if s.aborted {
            break;
        }
    }
    None
}
