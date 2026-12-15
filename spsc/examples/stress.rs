//! The stress test of `spsc::stress` against the fixed queue and each
//! planted bug: how many of `RUNS` runs of `N` values see a value out of
//! order. Run in release mode, as threads are meant to race:
//!
//!     cargo run --release --example stress

use spsc::{Fixed, Flavor, planted, stress};
use std::time::Instant;

const RUNS: u32 = 20;
const N: u64 = 1_000_000;

fn report<F: Flavor>(name: &str) {
    let start = Instant::now();
    let mut seen = 0;
    let mut example = None;
    for _ in 0..RUNS {
        if let Some(bad) = stress::<F>(N, 2) {
            seen += 1;
            example.get_or_insert(bad);
        }
    }
    let example = example.map_or("–".to_string(), |(want, got)| format!("expected {want}, got {got}"));
    println!("| {name} | {seen}/{RUNS} | {example} | {:.1}s |", start.elapsed().as_secs_f64());
}

fn main() {
    println!("| Queue | Runs that see a value out of order | Example | Time |");
    println!("|---|---|---|---|");
    report::<Fixed>("fixed");
    report::<planted::EarlyTail>("`EarlyTail`");
    report::<planted::RelaxedTail>("`RelaxedTail`");
}
