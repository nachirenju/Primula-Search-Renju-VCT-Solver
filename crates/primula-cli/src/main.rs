use primula_engine::renju_core::{Board, Coord, Game, PlayContext, Position, RuleSpec, Stone};
mod run_history;
use primula_engine::vcf::{Finish, VcfResult};
use primula_engine::defopt::{optimize_defence, DefOptOptions, Line};
use primula_engine::respond::{respond, RespondOptions, RespondStatus};
use primula_engine::{solve_vcf, solve_vct, SolveOptions, ThreatKind, VctStatus};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{Read, Write},
    process::{Command, ExitCode, Stdio},
    sync::{atomic::AtomicBool, Arc},
    time::Duration,
};

const USAGE: &str = "vct solve|vcf|respond|play (--notation MOVES | --cells FILE) [--side black|white] [--attacker black|white]
  solve options: [--time SECONDS] [--first COORD] [--optimize-defence SECONDS]
  vcf options: [--nodes N]
  respond options: --solution MOVES [--history MOVES] [--time SECONDS]
  play options: [--solution MOVES] [--time SECONDS] [--solve-time SECONDS] [--optimize-defence SECONDS]";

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
        "solve" => &["--time", "--first", "--optimize-defence"],
        "vcf" => &["--nodes"],
        "respond" => &["--solution", "--history", "--time"],
        "play" => &["--solution", "--time", "--solve-time", "--optimize-defence"],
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
    if command == "respond" {
        let solution = moves(get("--solution").ok_or("respond requires --solution")?)?;
        let history = moves(get("--history").unwrap_or(""))?;
        let seconds = seconds_option(get("--time"), "--time", 5.0)?;
        let r = respond(&position, attacker, &solution, &history, &respond_options(&solution, seconds, 0.0), cancel());
        return Ok(json!({
            "status": respond_status(r.status),
            "reply": r.reply.map(|c| c.label()),
            "threat": r.kind.map(|kind| format!("{kind:?}")),
            "before_vcf": r.before_vcf,
            "attacker_stuck": r.attacker_stuck,
            "elapsed_ms": r.elapsed.as_millis(),
            "detail": r.detail,
        }));
    }
    if command == "play" {
        return play(&position, attacker, &options);
    }
    if command == "solve" {
        let seconds = seconds_option(get("--time"), "--time", 30.0)?;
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
        let mut result = solve_vct(&position, attacker, &opts, cancel());
        run_history::record(&position, attacker, get("--notation").unwrap_or(""), &result, command)?;
        // 受けの最適化: 証明木の中から、受け側が最も粘る受け(VCF に入るまでが長い・攻めの邪魔をする)を選び直す
        let mut defence = Value::Null;
        if let Some(limit) = get("--optimize-defence") {
            let limit = seconds_option(Some(limit), "--optimize-defence", 20.0)?;
            if let (VctStatus::Proven, Some(proof)) = (result.status, result.proof.as_ref()) {
                let (line, report) = defend(&position, attacker, proof, &result.main_line, limit);
                result.main_line = line;
                defence = report;
            }
        }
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
            "defence": defence,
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
    let started = std::time::Instant::now();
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
    run_history::record_values(&position, attacker, get("--notation").unwrap_or(""), status,
        started.elapsed().as_secs_f64() * 1000.0, 0.0, None, command)?;
    Ok(
        json!({ "status": status, "attacker": colour_name(attacker), "moves": moves, "finish": finish }),
    )
}

fn cancel() -> Arc<AtomicBool> {
    Arc::new(AtomicBool::new(false))
}

fn seconds_option(value: Option<&str>, name: &str, default: f64) -> Result<f64, String> {
    let seconds = match value {
        Some(v) => v.parse::<f64>().map_err(|_| format!("Invalid {name}"))?,
        None => default,
    };
    if !seconds.is_finite() || !(0.001..=3600.0).contains(&seconds) {
        return Err(format!("{name} must be between 0.001 and 3600 seconds"));
    }
    Ok(seconds)
}

/// 座標の並び(連結・空白・カンマ・セミコロン区切り)
fn moves(text: &str) -> Result<Vec<Coord>, String> {
    let mut out = Vec::new();
    let mut chars = text.trim_start_matches('\u{feff}').chars().peekable();
    while let Some(letter) = chars.next() {
        if letter.is_ascii_whitespace() || letter == ',' || letter == ';' {
            continue;
        }
        let mut label = String::from(letter);
        while let Some(digit) = chars.next_if(char::is_ascii_digit) {
            label.push(digit);
        }
        out.push(Coord::parse_label(&label).map_err(|e| format!("{label}: {e}"))?);
    }
    Ok(out)
}

fn respond_options(solution: &[Coord], seconds: f64, min_think: f64) -> RespondOptions {
    RespondOptions {
        time_limit: Duration::from_secs_f64(seconds),
        // 不正解の筋で追う手数の上限: 問題の攻め側の手数 + 余裕 3
        max_attacker_moves: (solution.len().div_ceil(2) + 3).min(250) as u8,
        min_think: Duration::from_secs_f64(min_think),
        trust_book: true,
    }
}

fn respond_status(status: RespondStatus) -> &'static str {
    match status {
        RespondStatus::Five => "five",
        RespondStatus::Illegal => "illegal",
        RespondStatus::MissedBlock => "missed_block",
        RespondStatus::NotThreat => "not_threat",
        RespondStatus::Book => "book",
        RespondStatus::Forced => "forced",
        RespondStatus::Winning => "winning",
        RespondStatus::Refuted => "refuted",
        RespondStatus::Unknown => "unknown",
    }
}

/// 受けの最適化をかけて、(手順, 報告の JSON) を返す。最後まで終わらなければ元の手順のまま
fn defend(position: &Position, attacker: Stone, proof: &primula_engine::ProofTree, original: &Line, seconds: f64) -> (Line, Value) {
    let o = optimize_defence(
        position,
        attacker,
        proof,
        original,
        &SolveOptions::default(),
        &DefOptOptions { time_limit: Duration::from_secs_f64(seconds), ..DefOptOptions::default() },
        cancel(),
    );
    let complete = o.line.last().is_some_and(|m| m.1 == attacker) && !o.cancelled;
    let report = json!({
        "completed": complete,
        "changed": complete && o.changed,
        "timed_out": o.timed_out,
        "before_vcf_original": o.before_vcf_original,
        "before_vcf_optimized": o.before_vcf_optimized,
        "attacker_moves_original": o.depth_original,
        "attacker_moves_optimized": o.depth_optimized,
        "elapsed_ms": o.elapsed.as_millis(),
        "original_line": original.iter().map(|m| m.0.label()).collect::<Vec<_>>(),
    });
    (if complete { o.line } else { original.clone() }, report)
}

fn threat_name(kind: ThreatKind) -> String {
    format!("{kind:?}")
}

fn print_board(position: &Position, numbered: &[(Coord, usize)]) {
    let cells = position.board().cells();
    println!("    A  B  C  D  E  F  G  H  I  J  K  L  M  N  O");
    for row in 0..15 {
        print!("{:>2} ", 15 - row);
        for col in 0..15 {
            let i = row * 15 + col;
            let mark = match numbered.iter().find(|(c, _)| c.index() == i) {
                Some((_, n)) if *n < 100 => format!("{n:>2}"),
                _ => match cells[i] {
                    1 => " X".into(),
                    2 => " O".into(),
                    _ => " .".into(),
                },
            };
            print!("{mark} ");
        }
        println!();
    }
}

/// 問題として解く(対話): 利用者が攻め側を打ち、エンジンが受ける。
/// 解答手順(--solution)が無ければ、先に VCT を解いて受けを最適化した手順を作る。
fn play(position: &Position, attacker: Stone, options: &std::collections::BTreeMap<String, String>) -> Result<Value, String> {
    use std::io::BufRead;
    let get = |key: &str| options.get(key).map(String::as_str);
    let reply_seconds = seconds_option(get("--time"), "--time", 5.0)?;
    let solution: Vec<Coord> = match get("--solution") {
        Some(text) => moves(text)?,
        None => {
            let seconds = seconds_option(get("--solve-time"), "--solve-time", 30.0)?;
            eprintln!("Solving the problem ({seconds} s)...");
            let opts = SolveOptions { time_limit: Duration::from_secs_f64(seconds), ..SolveOptions::default() };
            let result = solve_vct(position, attacker, &opts, cancel());
            let (VctStatus::Proven, Some(proof)) = (result.status, result.proof.as_ref()) else {
                return Err(format!("No proven VCT for {} within {seconds} s ({:?})", colour_name(attacker), result.status));
            };
            let def = seconds_option(get("--optimize-defence"), "--optimize-defence", 20.0)?;
            eprintln!("Optimizing the defence ({def} s)...");
            defend(position, attacker, proof, &result.main_line, def).0.into_iter().map(|m| m.0).collect()
        }
    };
    let side = if attacker == Stone::Black { "Black" } else { "White" };
    println!("{side} to play and win in {} moves. Enter a coordinate (e.g. H8), 'undo', 'giveup' or 'quit'.", solution.len().div_ceil(2));
    let mut history: Vec<Coord> = Vec::new();
    let stdin = std::io::stdin();
    let result = loop {
        let mut game = Game::from_position(position.clone()).map_err(|e| e.to_string())?;
        for &c in &history {
            game.play(c).map_err(|e| e.to_string())?;
        }
        let numbered: Vec<(Coord, usize)> = history.iter().enumerate().map(|(k, &c)| (c, k + 1)).collect();
        print_board(game.position(), &numbered);
        print!("{side} move {}> ", history.len() / 2 + 1);
        std::io::stdout().flush().map_err(|e| e.to_string())?;
        let mut line = String::new();
        if stdin.lock().read_line(&mut line).map_err(|e| e.to_string())? == 0 {
            break "quit";
        }
        let input = line.trim();
        match input.to_ascii_lowercase().as_str() {
            "" => continue,
            "quit" | "q" => break "quit",
            "undo" | "u" => {
                history.truncate(history.len().saturating_sub(2));
                continue;
            }
            "giveup" | "g" => {
                println!("Solution: {}", solution.iter().map(|c| c.label()).collect::<Vec<_>>().join(" "));
                break "gave_up";
            }
            _ => {}
        }
        let Ok(at) = Coord::parse_label(&input.to_ascii_uppercase()) else {
            println!("Not a coordinate: {input}");
            continue;
        };
        history.push(at);
        let r = respond(position, attacker, &solution, &history, &respond_options(&solution, reply_seconds, 0.0), cancel());
        let kind = r.kind.map(threat_name).map(|k| format!(" ({k})")).unwrap_or_default();
        match r.status {
            RespondStatus::Five => {
                println!("{} - five. Solved!", at.label());
                break "solved";
            }
            RespondStatus::Illegal => {
                println!("{} cannot be played: {}", at.label(), r.detail);
                history.pop();
                continue;
            }
            RespondStatus::MissedBlock => {
                println!("{} does not stop the opponent's four. The opponent makes five at {}.", at.label(), r.reply.map(|c| c.label()).unwrap_or_default());
                break "failed";
            }
            RespondStatus::NotThreat => {
                println!("{} is not a threat. The defender is free to escape.", at.label());
                break "failed";
            }
            _ => {}
        }
        let Some(reply) = r.reply else {
            println!("No reply ({}).", r.detail);
            break "failed";
        };
        println!("{}{kind} -> reply {}", at.label(), reply.label());
        history.push(reply);
        if r.attacker_stuck {
            println!("The attack has run out of threats. Not solved.");
            break "failed";
        }
    };
    Ok(json!({
        "status": result,
        "attacker": colour_name(attacker),
        "moves": history.iter().map(|c| c.label()).collect::<Vec<_>>(),
        "solution": solution.iter().map(|c| c.label()).collect::<Vec<_>>(),
    }))
}

fn main() -> ExitCode {
    if env::var_os("PRIMULA_CLI_LOG_CHILD").is_none() {
        let args: Vec<_> = env::args_os().skip(1).collect();
        if args.first().is_some_and(|arg| matches!(arg.to_str(), Some("solve" | "vcf"))) {
            return match logged_run(&args) {
                Ok(0) => ExitCode::SUCCESS,
                Ok(_) => ExitCode::FAILURE,
                Err(e) => {
                    eprintln!("Failed to create search logs: {e}");
                    ExitCode::FAILURE
                }
            };
        }
    }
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

fn logged_run(args: &[std::ffi::OsString]) -> Result<i32, Box<dyn std::error::Error>> {
    let root = env::var_os("VCT_LOG_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::PathBuf::from("data/vct-cli-runs"));
    fs::create_dir_all(&root)?;
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos();
    let dir = root.join(format!("{stamp}-{}", std::process::id()));
    fs::create_dir(&dir)?;
    let mut input = fs::File::create(dir.join("input.txt"))?;
    writeln!(input, "args={args:?}")?;
    let mut settings: Vec<_> = env::vars_os()
        .filter(|(key, _)| key.to_string_lossy().starts_with("VCT_"))
        .collect();
    settings.sort_unstable();
    writeln!(input, "settings={settings:?}")?;
    for pair in args.windows(2) {
        if pair[0] == "--cells" {
            fs::copy(&pair[1], dir.join("input-cells.json"))?;
        }
    }
    let output = fs::File::create(dir.join("result.log"))?;
    let trace = fs::File::create(dir.join("search-trace.log"))?;
    let mut child = Command::new(env::current_exe()?)
        .args(args)
        .env("PRIMULA_CLI_LOG_CHILD", "1")
        .env("PRIMULA_CLI_RUN_DIR", &dir)
        .env("VCT_TRACE", "1")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let stdout = child.stdout.take().ok_or("missing stdout")?;
    let stderr = child.stderr.take().ok_or("missing stderr")?;
    let out_thread = std::thread::spawn(move || tee(stdout, output, std::io::stdout()));
    let err_thread = std::thread::spawn(move || tee(stderr, trace, std::io::stderr()));
    let status = child.wait()?;
    out_thread.join().map_err(|_| "stdout logging thread failed")??;
    err_thread.join().map_err(|_| "stderr logging thread failed")??;
    let code = status.code().unwrap_or(1);
    fs::write(dir.join("exit-status.txt"), format!("{code}\n"))?;
    Ok(code)
}

fn tee(mut source: impl Read, mut file: fs::File, mut display: impl Write) -> std::io::Result<()> {
    let mut buf = [0u8; 8192];
    loop {
        let n = source.read(&mut buf)?;
        if n == 0 { break; }
        file.write_all(&buf[..n])?;
        file.flush()?;
        display.write_all(&buf[..n])?;
        display.flush()?;
    }
    Ok(())
}
