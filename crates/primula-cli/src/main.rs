use primula_engine::renju_core::{Board, Coord, Game, PlayContext, Position, RuleSpec, Stone};
use primula_engine::vcf::{Finish, VcfResult};
use primula_engine::{solve_vcf, solve_vct, SolveOptions, VctStatus};
use serde_json::{json, Value};
use std::{
    env, fs,
    process::ExitCode,
    sync::{atomic::AtomicBool, Arc},
    time::Duration,
};

const USAGE: &str = "vct solve|vcf (--notation MOVES | --cells FILE) [--side black|white] [--attacker black|white]\n  solve options: [--time SECONDS] [--first COORD]\n  vcf options: [--nodes N]";

fn colour(value: &str) -> Result<Stone, String> {
    match value {
        "black" => Ok(Stone::Black),
        "white" => Ok(Stone::White),
        _ => Err(format!("Invalid colour: {value}")),
    }
}

fn colour_name(colour: Stone) -> &'static str {
    match colour {
        Stone::Black => "black",
        Stone::White => "white",
    }
}

fn notation(text: &str) -> Result<Position, String> {
    let mut game = Game::from_position(Position::new(
        Board::empty(),
        Stone::Black,
        RuleSpec::Renju,
        PlayContext::FreePlay,
    ))
    .map_err(|e| e.to_string())?;
    let mut chars = text.trim_start_matches('\u{feff}').chars().peekable();
    while let Some(letter) = chars.next() {
        if letter.is_ascii_whitespace() || letter == ',' || letter == ';' {
            continue;
        }
        let mut label = String::from(letter);
        while let Some(digit) = chars.next_if(char::is_ascii_digit) {
            label.push(digit);
        }
        let ply = game.moves().len() + 1;
        let at = Coord::parse_label(&label).map_err(|e| format!("Move {ply} ({label}): {e}"))?;
        game.play(at)
            .map_err(|e| format!("Move {ply} ({label}): {e}"))?;
    }
    Ok(game.position().clone())
}

fn parse_options(
    args: impl Iterator<Item = String>,
    allowed: &[&str],
) -> Result<std::collections::BTreeMap<String, String>, String> {
    let mut options = std::collections::BTreeMap::new();
    let mut args = args;
    while let Some(key) = args.next() {
        if !allowed.contains(&key.as_str()) {
            return Err(format!("Unknown option: {key}"));
        }
        let value = args
            .next()
            .ok_or_else(|| format!("Missing value for {key}"))?;
        if options.insert(key.clone(), value).is_some() {
            return Err(format!("Duplicate option: {key}"));
        }
    }
    Ok(options)
}

fn run(command: &str, args: impl Iterator<Item = String>) -> Result<Value, String> {
    let base = ["--notation", "--cells", "--side", "--attacker"];
    let mode_options: &[&str] = match command {
        "solve" => &["--time", "--first"],
        "vcf" => &["--nodes"],
        _ => return Err(format!("Unknown command: {command}")),
    };
    let allowed: Vec<_> = base
        .into_iter()
        .chain(mode_options.iter().copied())
        .collect();
    let options = parse_options(args, &allowed)?;
    let get = |key| options.get(key).map(String::as_str);
    let position = match (get("--notation"), get("--cells")) {
        (Some(text), None) if get("--side").is_none() => notation(text)?,
        (None, Some(file)) => {
            let side = colour(get("--side").ok_or("--cells requires --side")?)?;
            let input = fs::read(file).map_err(|e| format!("{file}: {e}"))?;
            let cells: Vec<u8> = serde_json::from_slice(&input).map_err(|e| e.to_string())?;
            let board = Board::try_from_cells(&cells).map_err(|e| e.to_string())?;
            Position::new(board, side, RuleSpec::Renju, PlayContext::FreePlay)
        }
        _ => {
            return Err(
                "Specify exactly one of --notation or --cells. Use --side with --cells only."
                    .into(),
            )
        }
    };
    Game::from_position(position.clone()).map_err(|e| format!("Invalid starting position: {e}"))?;
    let attacker = get("--attacker")
        .map(colour)
        .transpose()?
        .unwrap_or(position.side_to_move());
    if command == "solve" {
        let seconds = get("--time")
            .unwrap_or("30")
            .parse::<f64>()
            .map_err(|_| "Invalid --time")?;
        if !seconds.is_finite() || !(0.001..=3600.0).contains(&seconds) {
            return Err("--time must be between 0.001 and 3600 seconds".into());
        }
        let first = get("--first")
            .map(|label| Coord::parse_label(label).map_err(|e| e.to_string()))
            .transpose()?;
        if first.is_some_and(|c| position.board().cells()[c.index()] != 0) {
            return Err("--first must be an empty point".into());
        }
        let opts = SolveOptions {
            time_limit: Duration::from_secs_f64(seconds),
            root_moves: first.map(|c| vec![c.index()]),
            ..SolveOptions::default()
        };
        let result = solve_vct(&position, attacker, &opts, Arc::new(AtomicBool::new(false)));
        let status = match result.status {
            VctStatus::Proven => "proven",
            VctStatus::Likely => "likely",
            VctStatus::NotFound => "not_found",
            VctStatus::Timeout => "timeout",
            VctStatus::Cancelled => "cancelled",
            VctStatus::VerifyFailed => "verify_failed",
        };
        let line: Vec<_> = result.main_line.iter().map(|(c, side, threat)| json!({
            "at": c.label(), "stone": colour_name(*side), "threat": threat.map(|kind| format!("{kind:?}")),
        })).collect();
        return Ok(json!({
            "status": status, "attacker": colour_name(attacker), "line": line,
            "nodes": result.stats.nodes, "search_ms": result.stats.elapsed.as_millis(),
            "verify_ms": result.stats.verify_elapsed.as_millis(),
            "verification_error": result.verify_error.map(|error| error.message),
        }));
    }

    let nodes = get("--nodes")
        .unwrap_or("2000000")
        .parse::<u32>()
        .map_err(|_| "Invalid --nodes")?;
    if nodes == 0 {
        return Err("--nodes must be positive".into());
    }
    let label = |p| Coord::from_index(p).expect("engine coordinate").label();
    let (status, moves, finish) = match solve_vcf(&position, attacker, nodes) {
        VcfResult::Found(line) => {
            primula_engine::verify::replay_vcf(position.board(), attacker, &line)?;
            let finish = match line.finish {
                Finish::Five(p) => json!({ "kind": "five", "points": [label(p)] }),
                Finish::DoubleFour(points) => {
                    json!({ "kind": "double_four", "points": points.into_iter().map(label).collect::<Vec<_>>() })
                }
                Finish::ForbiddenStop(p) => {
                    json!({ "kind": "forbidden_stop", "points": [label(p)] })
                }
            };
            (
                "found",
                line.moves.into_iter().map(label).collect::<Vec<_>>(),
                finish,
            )
        }
        VcfResult::NotFound => ("not_found", Vec::new(), Value::Null),
        VcfResult::Unknown => ("unknown", Vec::new(), Value::Null),
    };
    Ok(
        json!({ "status": status, "attacker": colour_name(attacker), "moves": moves, "finish": finish }),
    )
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let command = args.next();
    match command.as_deref() {
        Some("--help" | "-h" | "help") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some(command) => match run(command, args) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}\n{USAGE}");
                ExitCode::FAILURE
            }
        },
        None => {
            eprintln!("{USAGE}");
            ExitCode::FAILURE
        }
    }
}
