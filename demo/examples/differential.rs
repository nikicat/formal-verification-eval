//! The buggy `IntervalSet` against the proved Lean model in `../model/`
//! (see `../../pbt/differential.rs`): for each comparison and generator,
//! how many of `SEEDS` runs of up to `CASES` cases find a difference, the
//! median number of cases to the first one, and one counterexample after
//! shrinking. Same table as `pbt.rs`, whose IntervalSet rows compare
//! against a list of the inserted ranges instead.
//!
//!     make model && cargo run --example differential
#![allow(dead_code)]

use playground_buggy as sut;

include!("../../pbt/properties.rs");
include!("../../pbt/differential.rs");

const MODEL: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../model/.lake/build/bin/intervalset-model");
// The pre-verification code has no `remove_range`: only inserts and contains.
const REMOVE: bool = false;

fn sut_remove_range(_: &mut sut::interval_set::IntervalSet<u32>, _: u32, _: u32) {
    unreachable!("REMOVE is false")
}

const SEEDS: u64 = 20;
const CASES: u32 = 10_000;

fn main() {
    println!("| Check | Generator | Runs that fail | Median cases to failure | Shrunk counterexample | Time |");
    println!("|---|---|---|---|---|---|");
    for c in differential_checks() {
        let start = std::time::Instant::now();
        let runs: Vec<Run> = (0..SEEDS).map(|s| c.run(CASES, s)).collect();
        let mut firsts: Vec<u64> = runs.iter().filter_map(|r| r.first_failure).collect();
        firsts.sort();
        let median = firsts.get(firsts.len() / 2).map_or("–".to_string(), |n| n.to_string());
        let example = runs.iter().find_map(|r| r.shrunk.clone()).unwrap_or_else(|| "–".to_string());
        println!(
            "| {} | {} | {}/{} | {} | `{}` | {:.1}s",
            c.function, c.generator, firsts.len(), SEEDS, median, example.replace('|', "\\|"),
            start.elapsed().as_secs_f64()
        );
    }
}
