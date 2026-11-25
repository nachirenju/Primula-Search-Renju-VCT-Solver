use primula_engine::renju_core::{Board, Coord, Game, PlayContext, Position, RuleSpec, Stone};
use primula_engine::{solve_vct, SolveOptions, VctStatus};
use std::sync::{atomic::AtomicBool, Arc};
use std::time::Duration;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut game = Game::from_position(Position::new(
        Board::empty(),
        Stone::Black,
        RuleSpec::Renju,
        PlayContext::FreePlay,
    ))?;
    for point in ["H8", "H9", "I8", "G9", "J8", "F9", "K8", "A1"] {
        game.play(Coord::parse_label(point)?)?;
    }

    let position = game.position();
    let options = SolveOptions {
        time_limit: Duration::from_secs(5),
        ..SolveOptions::default()
    };
    let cancel = Arc::new(AtomicBool::new(false));
    let result = solve_vct(position, position.side_to_move(), &options, cancel);
    assert_eq!(result.status, VctStatus::Proven);
    for (at, stone, kind) in result.main_line {
        println!("{stone:?} {} {kind:?}", at.label());
    }
    Ok(())
}
