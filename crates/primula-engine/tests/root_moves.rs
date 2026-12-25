//! 初手の指定(root_moves)と、相手に五の点が2つあるときの即五。
use primula_engine::renju_core::{Board, Coord, PlayContext, Position, RuleSpec, Stone};
use primula_engine::respond::{respond, RespondOptions, RespondStatus};
use primula_engine::{solve_vct, SolveOptions, VctResult, VctStatus};
use std::sync::{atomic::AtomicBool, Arc};
use std::time::Duration;

fn at(label: &str) -> Coord {
    Coord::parse_label(label).unwrap()
}

fn position(black: &str, white: &str) -> Position {
    let mut cells = [0u8; 225];
    for (stones, value) in [(black, 1), (white, 2)] {
        for label in stones.split_whitespace() {
            cells[at(label).index()] = value;
        }
    }
    Position::new(Board::try_from_cells(&cells).unwrap(), Stone::Black, RuleSpec::Renju, PlayContext::FreePlay)
}

fn solve(pos: &Position, roots: Option<&[&str]>) -> VctResult {
    let opt = SolveOptions {
        time_limit: Duration::from_secs(10),
        tt_entries_log2: 16,
        root_moves: roots.map(|r| r.iter().map(|m| at(m).index()).collect()),
        ..Default::default()
    };
    solve_vct(pos, Stone::Black, &opt, Arc::new(AtomicBool::new(false)))
}

fn assert_wins_from(pos: &Position, first: &str) {
    let r = solve(pos, Some(&[first]));
    assert_eq!(r.status, VctStatus::Proven, "{first}: {:?}", r.verify_error);
    assert_eq!(r.main_line[0].0, at(first));
}

/// 活三(G8・K8 から VCF)。指定手から勝てるときだけ、その手から始まる証明を返す。
#[test]
fn proof_starts_with_the_requested_move_even_if_another_vcf_exists() {
    let pos = position("H8 I8 J8", "A1 O1 A15");
    assert_eq!(solve(&pos, None).status, VctStatus::Proven);
    assert_wins_from(&pos, "G8");
    assert_wins_from(&pos, "K8");
    for losing in ["O15", "A8"] {
        let r = solve(&pos, Some(&[losing]));
        assert_eq!(r.status, VctStatus::NotFound, "{losing}");
        assert!(r.main_line.is_empty());
    }
    // 複数指定: 勝てる手だけが選ばれる
    let r = solve(&pos, Some(&["O15", "G8"]));
    assert_eq!(r.status, VctStatus::Proven);
    assert_eq!(r.main_line[0].0, at("G8"));
}

/// 相手に五の点が2つあっても、自分が先に五を打てば勝ち。
#[test]
fn immediate_five_wins_against_two_defender_fives() {
    let pos = position("H8 I8 J8 K8", "E3 F3 G3 H3");
    let r = solve(&pos, None);
    assert_eq!(r.status, VctStatus::Proven, "{:?}", r.verify_error);
    assert_eq!(r.main_line.len(), 1);
    for five in ["G8", "L8"] {
        assert_wins_from(&pos, five);
        let x = respond(&pos, Stone::Black, &[], &[at(five)], &RespondOptions::default(), Arc::new(AtomicBool::new(false)));
        assert_eq!(x.status, RespondStatus::Five);
    }
    // 五を打たなければ、どこに打っても負け
    for other in ["D3", "I3", "A1"] {
        assert_eq!(solve(&pos, Some(&[other])).status, VctStatus::NotFound, "{other}");
    }
}

/// 五がなければ、相手の五の点が2つある局面は従来どおり勝ちにならない。
#[test]
fn two_defender_fives_without_own_five_is_not_a_win() {
    let pos = position("H8 I8 J8", "E3 F3 G3 H3");
    assert_eq!(solve(&pos, None).status, VctStatus::NotFound);
    assert_eq!(solve(&pos, Some(&["K8"])).status, VctStatus::NotFound);
}

/// 相手の四(止め点 H3)を止めない指定手を、止める手に置き換えて証明しない。
#[test]
fn requested_move_must_block_a_defender_four() {
    // H3 で止めると H 列が四になり、H7(または H2)で五
    let pos = position("H4 H5 H6 C3", "D3 E3 F3 G3");
    assert_wins_from(&pos, "H3");
    for other in ["H7", "A1"] {
        assert_eq!(solve(&pos, Some(&[other])).status, VctStatus::NotFound, "{other}");
    }
}
