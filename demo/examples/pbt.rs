//! The properties in `../pbt/properties.rs` and `../pbt/blind.rs`, against
//! the planted bugs:
//! for each property and generator, how many of `SEEDS` independent runs of
//! up to `CASES` cases find a failure, the median number of cases to the
//! first one, and one counterexample after shrinking.
//!
//!     cargo run --example pbt          (debug build: overflow panics)

use playground_buggy as sut;

include!("../../pbt/properties.rs");
include!("../../pbt/blind.rs");

const SEEDS: u64 = 20;
const CASES: u32 = 10_000;

fn main() {
    // Panics are counted as failures; keep their messages off the terminal.
    std::panic::set_hook(Box::new(|_| {}));
    println!("| Function | Generator | Runs that fail | Median cases to failure | Shrunk counterexample | Kinds of failure seen | Time |");
    println!("|---|---|---|---|---|---|---|");
    for c in checks().into_iter().chain(blind_checks()) {
        let start = std::time::Instant::now();
        let runs: Vec<Run> = (0..SEEDS).map(|s| c.run(CASES, s)).collect();
        let mut firsts: Vec<u64> = runs.iter().filter_map(|r| r.first_failure).collect();
        firsts.sort();
        let median = firsts.get(firsts.len() / 2).map_or("–".to_string(), |n| n.to_string());
        let example = runs.iter().find_map(|r| r.shrunk.clone()).unwrap_or_else(|| "–".to_string());
        let kinds: BTreeSet<&String> = runs.iter().flat_map(|r| &r.kinds).collect();
        println!(
            "| {} | {} | {}/{} | {} | `{}` | {} | {:.1}s",
            c.function, c.generator, firsts.len(), SEEDS, median, example.replace('|', "\\|"),
            kinds.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(", "),
            start.elapsed().as_secs_f64()
        );
    }
}
