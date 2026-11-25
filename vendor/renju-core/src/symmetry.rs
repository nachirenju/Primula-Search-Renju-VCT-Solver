use crate::{Board, Coord, Position};
/// Viewer-compatible D4 numbering. No color exchange.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Symmetry {
    T0,
    T1,
    T2,
    T3,
    T4,
    T5,
    T6,
    T7,
}
impl Symmetry {
    pub const ALL: [Self; 8] = [
        Self::T0,
        Self::T1,
        Self::T2,
        Self::T3,
        Self::T4,
        Self::T5,
        Self::T6,
        Self::T7,
    ];
    pub fn apply(self, c: Coord) -> Coord {
        let (x, y) = (c.x() as usize, c.y() as usize);
        let (a, b) = match self {
            Self::T0 => (x, y),
            Self::T1 => (y, 14 - x),
            Self::T2 => (14 - x, 14 - y),
            Self::T3 => (14 - y, x),
            Self::T4 => (x, 14 - y),
            Self::T5 => (y, x),
            Self::T6 => (14 - x, y),
            Self::T7 => (14 - y, 14 - x),
        };
        Coord::new(a, b).unwrap()
    }
    pub fn inverse(self) -> Self {
        match self {
            Self::T1 => Self::T3,
            Self::T3 => Self::T1,
            s => s,
        }
    }
    pub fn then(self, next: Self) -> Self {
        let c = Coord::new(1, 2).unwrap();
        Self::ALL
            .into_iter()
            .find(|&s| s.apply(c) == next.apply(self.apply(c)))
            .unwrap()
    }
    pub fn board(self, b: &Board) -> Board {
        let mut cells = [0; 225];
        for (i, &v) in b.cells().iter().enumerate() {
            cells[self.apply(Coord::from_index(i).unwrap()).index()] = v;
        }
        Board::try_from_cells(&cells).unwrap()
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExactKey {
    rules: crate::RuleSpec,
    side: crate::Stone,
    context: crate::PlayContext,
    packed: [u8; 57],
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CanonicalKey(ExactKey);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegacyViewerHash(pub u64);
#[derive(Clone, Debug)]
pub struct CanonicalPosition {
    pub position: Position,
    pub key: CanonicalKey,
    pub to_canonical: Symmetry,
}
fn pack(b: &Board) -> [u8; 57] {
    let mut p = [0; 57];
    for (i, &v) in b.cells().iter().enumerate() {
        p[i / 4] |= v << (2 * (i % 4));
    }
    p
}
pub fn exact_key(p: &Position) -> ExactKey {
    ExactKey {
        rules: p.rules(),
        side: p.side_to_move(),
        context: p.context(),
        packed: pack(p.board()),
    }
}
/// Lexicographic packed-board minimum, independent of the legacy random table.
/// Equal boards choose the lowest viewer transform number.
pub fn canonicalize(p: &Position) -> CanonicalPosition {
    let mut best = p.clone();
    let mut packed = pack(p.board());
    let mut t = Symmetry::T0;
    for s in Symmetry::ALL {
        let b = s.board(p.board());
        let candidate = pack(&b);
        if candidate < packed {
            packed = candidate;
            best = Position::new(b, p.side_to_move(), p.rules(), p.context());
            t = s;
        }
    }
    CanonicalPosition {
        key: CanonicalKey(exact_key(&best)),
        position: best,
        to_canonical: t,
    }
}
pub fn legacy_viewer_hash(b: &Board) -> LegacyViewerHash {
    let mut table = [[0u64; 2]; 225];
    let mut seed = 0x123456789abcdef0u64;
    for cell in &mut table {
        for v in cell {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            *v = seed;
        }
    }
    LegacyViewerHash(
        Symmetry::ALL
            .into_iter()
            .map(|s| {
                let mut h = 0;
                for (i, &v) in b.cells().iter().enumerate() {
                    if v != 0 {
                        h ^= table[s.apply(Coord::from_index(i).unwrap()).index()][v as usize - 1]
                    }
                }
                h
            })
            .min()
            .unwrap(),
    )
}
