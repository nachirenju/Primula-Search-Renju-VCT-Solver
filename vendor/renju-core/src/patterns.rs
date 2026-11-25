//! Current-board line witnesses. Viewer five-cell/four and six-cell/straight-four
//! scanning policy adapted to return coordinates; legality remains in Position::inspect.
use super::{Board, Cell, Coord, DIRS, MoveEffect, Position, Stone};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "camelCase"))]
pub enum PatternKind {
    Five,
    StraightFour,
    Four,
    OpenThree,
    Two,
}

/// Stones in line order, without imaginary stones in gaps. `extensions` are
/// legal next points: win / straight four / open three for four / three / two.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct PatternLine {
    pub kind: PatternKind,
    pub stone: Stone,
    pub stones: Vec<Coord>,
    pub extensions: Vec<Coord>,
}

impl Position {
    /// Analyze both colors independently of turn, without modifying the position.
    /// Existing wins elsewhere do not stop research-board analysis.
    pub fn detect_patterns(&self) -> Vec<PatternLine> {
        let mut result = Vec::new();
        for (dx, dy) in DIRS {
            for y in 0..15 {
                for x in 0..15 {
                    if coord(x - dx, y - dy).is_some() {
                        continue;
                    }
                    let mut line = Vec::new();
                    let (mut a, mut b) = (x, y);
                    while let Some(at) = coord(a, b) {
                        line.push(at);
                        a += dx;
                        b += dy;
                    }
                    if line.len() < 5 {
                        continue;
                    }
                    for stone in [Stone::Black, Stone::White] {
                        self.scan_patterns(&line, stone, (dx, dy), &mut result);
                    }
                }
            }
        }
        // Stable across repeated calls. D4 transforms may reverse the order of a line.
        result.sort_by_key(|p| (p.kind, p.stone.value(), p.stones.clone()));
        result
    }

    fn scan_patterns(
        &self,
        line: &[Coord],
        stone: Stone,
        dir: (i32, i32),
        result: &mut Vec<PatternLine>,
    ) {
        let own = Cell::from(stone);
        let board = self.board();
        let mut winning = BTreeSet::new();
        let mut start = 0;
        while start < line.len() {
            if board.get(line[start]) != own {
                start += 1;
                continue;
            }
            let mut end = start + 1;
            while end < line.len() && board.get(line[end]) == own {
                end += 1;
            }
            if end - start >= 5
                && board.wins_in_direction(line[start], stone, self.rules(), dir.0, dir.1)
            {
                let stones = line[start..end].to_vec();
                winning.extend(stones.iter().copied());
                result.push(PatternLine {
                    kind: PatternKind::Five,
                    stone,
                    stones,
                    extensions: vec![],
                });
            }
            start = end;
        }
        // Group the same four stones before classifying: .XXXX. is one straight
        // four with two winning points, not two overlapping fours.
        let mut fours: BTreeMap<Vec<Coord>, BTreeSet<Coord>> = BTreeMap::new();
        for window in line.windows(5) {
            let stones: Vec<_> = window
                .iter()
                .copied()
                .filter(|&c| board.get(c) == own)
                .collect();
            let gaps: Vec<_> = window
                .iter()
                .copied()
                .filter(|&c| board.get(c) == Cell::Empty)
                .collect();
            if stones.len() != 4 || gaps.len() != 1 || stones.iter().any(|c| winning.contains(c)) {
                continue;
            }
            if self.winning_extension(board, gaps[0], stone, dir) {
                fours.entry(stones).or_default().insert(gaps[0]);
            }
        }
        for (stones, extensions) in fours {
            let contiguous = stones.windows(2).all(|p| {
                i32::from(p[1].x()) - i32::from(p[0].x()) == dir.0
                    && i32::from(p[1].y()) - i32::from(p[0].y()) == dir.1
            });
            let kind = if contiguous && extensions.len() == 2 {
                PatternKind::StraightFour
            } else {
                PatternKind::Four
            };
            result.push(PatternLine {
                kind,
                stone,
                stones,
                extensions: extensions.into_iter().collect(),
            });
        }
        let mut lower: BTreeMap<(PatternKind, Vec<Coord>), BTreeSet<Coord>> = BTreeMap::new();
        for window in line.windows(6) {
            if board.get(window[0]) != Cell::Empty || board.get(window[5]) != Cell::Empty {
                continue;
            }
            let middle = &window[1..5];
            let stones: Vec<_> = middle
                .iter()
                .copied()
                .filter(|&c| board.get(c) == own)
                .collect();
            let gaps: Vec<_> = middle
                .iter()
                .copied()
                .filter(|&c| board.get(c) == Cell::Empty)
                .collect();
            if stones.len() + gaps.len() != 4 {
                continue;
            }
            let kind = match stones.len() {
                3 => PatternKind::OpenThree,
                2 => PatternKind::Two,
                _ => continue,
            };
            for &at in &gaps {
                // A three is not an extension that already wins in another direction.
                if self.inspect_on(board, at, stone) != Ok(MoveEffect::Continue) {
                    continue;
                }
                let mut next = board.clone();
                next.cells[at.index()] = stone.value();
                let valid = if kind == PatternKind::OpenThree {
                    self.open_four_ends(&next, window, stone, dir)
                } else {
                    // User-defined two: one legal addition must make an actual
                    // open three containing these two stones and the new stone.
                    let rest = *gaps.iter().find(|&&p| p != at).expect("two gaps");
                    if self.inspect_on(&next, rest, stone) != Ok(MoveEffect::Continue) {
                        false
                    } else {
                        let mut four = next;
                        four.cells[rest.index()] = stone.value();
                        self.open_four_ends(&four, window, stone, dir)
                    }
                };
                if valid {
                    lower.entry((kind, stones.clone())).or_default().insert(at);
                }
            }
        }
        for ((kind, stones), extensions) in lower {
            result.push(PatternLine {
                kind,
                stone,
                stones,
                extensions: extensions.into_iter().collect(),
            });
        }
    }
    fn inspect_on(
        &self,
        board: &Board,
        at: Coord,
        stone: Stone,
    ) -> Result<MoveEffect, super::Error> {
        Position::new(board.clone(), stone, self.rules(), self.context()).inspect(at)
    }
    fn winning_extension(&self, board: &Board, at: Coord, stone: Stone, dir: (i32, i32)) -> bool {
        if self.inspect_on(board, at, stone) != Ok(MoveEffect::Win { winner: stone }) {
            return false;
        }
        let mut next = board.clone();
        next.cells[at.index()] = stone.value();
        next.wins_in_direction(at, stone, self.rules(), dir.0, dir.1)
    }
    fn open_four_ends(
        &self,
        board: &Board,
        window: &[Coord],
        stone: Stone,
        dir: (i32, i32),
    ) -> bool {
        self.winning_extension(board, window[0], stone, dir)
            && self.winning_extension(board, window[5], stone, dir)
    }
}
fn coord(x: i32, y: i32) -> Option<Coord> {
    if x < 0 || y < 0 {
        None
    } else {
        Coord::new(x as usize, y as usize).ok()
    }
}
