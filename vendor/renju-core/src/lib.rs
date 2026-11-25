//! GUI-independent Renju primitives. See the package README for policies and limits.
#![doc = include_str!("../README.md")]
#[allow(dead_code, clippy::all)] // Preserved viewer algorithm; see provenance and focused changes.
mod forbidden;
mod patterns;
mod symmetry;
pub use forbidden::BlackForbiddenKind as ForbiddenKind;
pub use patterns::{PatternKind, PatternLine};
pub use symmetry::*;
mod model {
    pub const BOARD_SIZE: usize = 15;
    pub const BOARD_CELLS: usize = 225;
}

use std::fmt;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    OutOfBounds,
    InvalidLabel,
    InvalidShape,
    InvalidCellValue,
    Occupied,
    Forbidden(ForbiddenKind),
    GameOver,
    ExistingWinningLine,
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for Error {}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    feature = "serde",
    serde(try_from = "(usize, usize)", into = "(usize, usize)")
)]
pub struct Coord {
    x: u8,
    y: u8,
}
impl Coord {
    pub fn new(x: usize, y: usize) -> Result<Self, Error> {
        if x < 15 && y < 15 {
            Ok(Self {
                x: x as u8,
                y: y as u8,
            })
        } else {
            Err(Error::OutOfBounds)
        }
    }
    pub fn from_index(i: usize) -> Result<Self, Error> {
        if i < 225 {
            Self::new(i % 15, i / 15)
        } else {
            Err(Error::OutOfBounds)
        }
    }
    pub fn x(self) -> u8 {
        self.x
    }
    pub fn y(self) -> u8 {
        self.y
    }
    pub fn index(self) -> usize {
        self.y as usize * 15 + self.x as usize
    }
    pub fn parse_label(s: &str) -> Result<Self, Error> {
        let b = s.as_bytes();
        if b.len() < 2
            || !(b'a'..=b'o').contains(&b[0].to_ascii_lowercase())
            || !b[1..].iter().all(u8::is_ascii_digit)
        {
            return Err(Error::InvalidLabel);
        }
        let r = s[1..].parse::<usize>().map_err(|_| Error::InvalidLabel)?;
        if !(1..=15).contains(&r) {
            return Err(Error::OutOfBounds);
        }
        Self::new((b[0].to_ascii_lowercase() - b'a') as usize, 15 - r)
    }
    pub fn label(self) -> String {
        format!("{}{}", (b'A' + self.x) as char, 15 - self.y)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum Stone {
    Black,
    White,
}
impl Stone {
    pub fn other(self) -> Self {
        match self {
            Self::Black => Self::White,
            Self::White => Self::Black,
        }
    }
    pub(crate) fn value(self) -> u8 {
        match self {
            Self::Black => 1,
            Self::White => 2,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum Cell {
    Empty = 0,
    Black = 1,
    White = 2,
}
impl From<Stone> for Cell {
    fn from(s: Stone) -> Self {
        match s {
            Stone::Black => Self::Black,
            Stone::White => Self::White,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "Vec<u8>", into = "Vec<u8>"))]
pub struct Board {
    cells: [u8; 225],
}
impl Default for Board {
    fn default() -> Self {
        Self::empty()
    }
}
impl Board {
    pub fn empty() -> Self {
        Self { cells: [0; 225] }
    }
    pub fn try_from_cells(c: &[u8]) -> Result<Self, Error> {
        if c.len() != 225 {
            return Err(Error::InvalidShape);
        }
        if c.iter().any(|&v| v > 2) {
            return Err(Error::InvalidCellValue);
        }
        let mut b = Self::empty();
        b.cells.copy_from_slice(c);
        Ok(b)
    }
    pub fn cells(&self) -> &[u8; 225] {
        &self.cells
    }
    pub fn get(&self, c: Coord) -> Cell {
        match self.cells[c.index()] {
            0 => Cell::Empty,
            1 => Cell::Black,
            _ => Cell::White,
        }
    }
    fn line(&self, c: Coord, s: Stone, dx: i32, dy: i32) -> usize {
        let mut n = 1;
        for sign in [-1, 1] {
            let (mut x, mut y) = (i32::from(c.x) + dx * sign, i32::from(c.y) + dy * sign);
            while (0..15).contains(&x)
                && (0..15).contains(&y)
                && self.cells[y as usize * 15 + x as usize] == s.value()
            {
                n += 1;
                x += dx * sign;
                y += dy * sign;
            }
        }
        n
    }
    fn wins(&self, c: Coord, s: Stone, r: RuleSpec) -> bool {
        DIRS.iter()
            .any(|&(dx, dy)| self.wins_in_direction(c, s, r, dx, dy))
    }
    fn wins_in_direction(&self, c: Coord, s: Stone, r: RuleSpec, dx: i32, dy: i32) -> bool {
        let n = self.line(c, s, dx, dy);
        match r {
            RuleSpec::Freestyle => n >= 5,
            RuleSpec::ExactFive => n == 5,
            RuleSpec::Renju => {
                if s == Stone::Black {
                    n == 5
                } else {
                    n >= 5
                }
            }
        }
    }
}
const DIRS: [(i32, i32); 4] = [(1, 0), (0, 1), (1, 1), (1, -1)];
/// Version 1 stone rules only; opening protocols and player/color assignment are external.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum RuleSpec {
    Renju,
    Freestyle,
    ExactFive,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PlayContext {
    FreePlay,
}
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
pub struct Position {
    board: Board,
    side: Stone,
    rules: RuleSpec,
    context: PlayContext,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum MoveEffect {
    Continue,
    Win { winner: Stone },
    DrawFullBoard,
}
impl Position {
    pub fn new(board: Board, side: Stone, rules: RuleSpec, context: PlayContext) -> Self {
        Self {
            board,
            side,
            rules,
            context,
        }
    }
    pub fn board(&self) -> &Board {
        &self.board
    }
    pub fn side_to_move(&self) -> Stone {
        self.side
    }
    pub fn rules(&self) -> RuleSpec {
        self.rules
    }
    pub fn context(&self) -> PlayContext {
        self.context
    }
    pub fn forbidden(&self, c: Coord) -> Result<Option<ForbiddenKind>, Error> {
        if self.board.get(c) != Cell::Empty {
            return Err(Error::Occupied);
        }
        Ok(if self.rules == RuleSpec::Renju {
            forbidden::is_forbidden(self.board.cells, c.index())
        } else {
            None
        })
    }
    pub fn forbidden_points(&self) -> Vec<(Coord, ForbiddenKind)> {
        (0..225)
            .filter_map(|i| {
                let c = Coord::from_index(i).unwrap();
                self.forbidden(c).ok().flatten().map(|k| (c, k))
            })
            .collect()
    }
    pub fn inspect(&self, c: Coord) -> Result<MoveEffect, Error> {
        if self.board.get(c) != Cell::Empty {
            return Err(Error::Occupied);
        }
        if self.side == Stone::Black
            && let Some(k) = self.forbidden(c)?
        {
            return Err(Error::Forbidden(k));
        }
        let mut b = self.board.clone();
        b.cells[c.index()] = self.side.value();
        Ok(if b.wins(c, self.side, self.rules) {
            MoveEffect::Win { winner: self.side }
        } else if b.cells.iter().all(|&v| v != 0) {
            MoveEffect::DrawFullBoard
        } else {
            MoveEffect::Continue
        })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
pub struct Move {
    pub at: Coord,
    pub stone: Stone,
}
#[derive(Clone, Debug)]
pub struct Game {
    position: Position,
    status: MoveEffect,
    initial: Position,
    moves: Vec<Move>,
    future: Vec<Move>,
}
impl Game {
    /// Rejects initial winning lines; research boards remain representable as Position.
    pub fn from_position(p: Position) -> Result<Self, Error> {
        for i in 0..225 {
            let c = Coord::from_index(i)?;
            let s = match p.board.get(c) {
                Cell::Empty => continue,
                Cell::Black => Stone::Black,
                Cell::White => Stone::White,
            };
            if p.board.wins(c, s, p.rules)
                || (p.rules == RuleSpec::Renju
                    && s == Stone::Black
                    && DIRS.iter().any(|&(dx, dy)| p.board.line(c, s, dx, dy) > 5))
            {
                return Err(Error::ExistingWinningLine);
            }
        }
        let status = if p.board.cells.iter().all(|&v| v != 0) {
            MoveEffect::DrawFullBoard
        } else {
            MoveEffect::Continue
        };
        Ok(Self {
            initial: p.clone(),
            position: p,
            status,
            moves: vec![],
            future: vec![],
        })
    }
    pub fn position(&self) -> &Position {
        &self.position
    }
    pub fn status(&self) -> MoveEffect {
        self.status
    }
    pub fn moves(&self) -> &[Move] {
        &self.moves
    }
    /// Whether an undone move can be replayed.
    pub fn can_redo(&self) -> bool {
        !self.future.is_empty()
    }
    pub fn play(&mut self, c: Coord) -> Result<MoveEffect, Error> {
        if self.status != MoveEffect::Continue {
            return Err(Error::GameOver);
        }
        let effect = self.position.inspect(c)?;
        let m = Move {
            at: c,
            stone: self.position.side,
        };
        self.position.board.cells[c.index()] = m.stone.value();
        self.position.side = m.stone.other();
        self.moves.push(m);
        self.future.clear();
        self.status = effect;
        Ok(effect)
    }
    pub fn undo(&mut self) -> Option<Move> {
        let m = self.moves.pop()?;
        self.position.board.cells[m.at.index()] = 0;
        self.position.side = m.stone;
        self.status = MoveEffect::Continue;
        self.future.push(m);
        Some(m)
    }
    pub fn redo(&mut self) -> Option<Move> {
        let m = self.future.pop()?;
        let remaining = self.future.clone();
        self.play(m.at).expect("validated history");
        self.future = remaining;
        Some(m)
    }
    pub fn initial_position(&self) -> &Position {
        &self.initial
    }
}
#[derive(Clone, Debug, Default)]
pub struct BoardEditor {
    board: Board,
}
impl BoardEditor {
    pub fn from_board(board: Board) -> Self {
        Self { board }
    }
    pub fn set(&mut self, c: Coord, v: Cell) {
        self.board.cells[c.index()] = v as u8;
    }
    pub fn remove(&mut self, c: Coord) {
        self.set(c, Cell::Empty)
    }
    pub fn snapshot(&self) -> Board {
        self.board.clone()
    }
    pub fn into_position(self, side: Stone, rules: RuleSpec, context: PlayContext) -> Position {
        Position::new(self.board, side, rules, context)
    }
}

impl TryFrom<(usize, usize)> for Coord {
    type Error = Error;
    fn try_from((x, y): (usize, usize)) -> Result<Self, Error> {
        Self::new(x, y)
    }
}
impl From<Coord> for (usize, usize) {
    fn from(c: Coord) -> Self {
        (c.x as usize, c.y as usize)
    }
}
impl TryFrom<Vec<u8>> for Board {
    type Error = Error;
    fn try_from(v: Vec<u8>) -> Result<Self, Error> {
        Self::try_from_cells(&v)
    }
}
impl From<Board> for Vec<u8> {
    fn from(b: Board) -> Self {
        b.cells.to_vec()
    }
}
