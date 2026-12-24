use primula_engine::renju_core::{Position, Stone};
use serde_json::{json, Value};
use std::io::Write;
use primula_engine::VctResult;

pub fn record(pos: &Position, attacker: Stone, notation: &str, result: &VctResult, command: &str) -> Result<(), String> {
    record_values(pos, attacker, notation, &format!("{:?}", result.status), result.stats.elapsed.as_secs_f64() * 1000.0, result.stats.verify_elapsed.as_secs_f64() * 1000.0, Some(result.stats.nodes), command)
}

pub fn record_values(pos: &Position, attacker: Stone, notation: &str, status: &str, elapsed_ms: f64, verify_ms: f64, nodes: Option<u64>, command: &str) -> Result<(), String> {
    let Some(run_dir) = std::env::var_os("PRIMULA_CLI_RUN_DIR").map(std::path::PathBuf::from) else { return Ok(()) };
    let root = run_dir.parent().ok_or("ログ保存先が不正です")?;
    let cells: String = pos.board().cells().iter().map(|v| char::from(b'0' + *v)).collect();
    let key = format!("{:?}-{:?}-{cells}", attacker, pos.side_to_move());
    let history = root.join("history");
    std::fs::create_dir_all(&history).map_err(|e| e.to_string())?;
    let mut files: Vec<_> = std::fs::read_dir(&history).map_err(|e| e.to_string())?
        .filter_map(Result::ok).map(|e| e.path()).collect();
    files.sort_unstable();
    let previous = files.iter().rev().filter_map(|p| {
        let data = std::fs::read(p).ok()?;
        let value: Value = serde_json::from_slice(&data).ok()?;
        (value["key"].as_str() == Some(&key) && value["command"].as_str() == Some(command)).then_some(value)
    }).next();
    let args = std::fs::read_to_string(run_dir.join("input.txt")).map_err(|e| e.to_string())?;
    let current = json!({"key":key,"notation":notation,"command":command,"args":args,"status":status,"elapsed_ms":elapsed_ms,"verify_ms":verify_ms,"nodes":nodes});
    let mut log = std::fs::OpenOptions::new().create(true).append(true).open(run_dir.join("comparison.jsonl")).map_err(|e| e.to_string())?;
    let comparison = previous.as_ref().map(|p| {
        let before = p["elapsed_ms"].as_f64().unwrap_or(0.0);
        json!({"previous":p,"difference_ms":elapsed_ms-before,"ratio":if before > 0.0 { Some(elapsed_ms/before) } else { None }})
    });
    writeln!(log, "{}", json!({"current":current,"comparison":comparison})).map_err(|e| e.to_string())?;
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(|e| e.to_string())?.as_nanos();
    std::fs::write(history.join(format!("{stamp}-{}.json", std::process::id())), current.to_string()).map_err(|e| e.to_string())?;
    Ok(())
}
