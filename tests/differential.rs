//! The fixed `IntervalSet` against the proved Lean model in `model/`, on
//! random operations: the two must always agree (see
//! `pbt/differential.rs`). Needs the compiled model: `make differential`
//! builds it and runs this test.
#![allow(dead_code)]

use playground as sut;

include!("../pbt/properties.rs");
include!("../pbt/differential.rs");

const MODEL: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/model/.lake/build/bin/intervalset-model");
const REMOVE: bool = true;

fn sut_remove_range(s: &mut sut::interval_set::IntervalSet<u32>, a: u32, b: u32) {
    s.remove_range(a, b);
}

#[test]
#[ignore = "needs the Lean model: run `make differential`"]
fn agrees_with_model() {
    for c in differential_checks() {
        let run = c.run(5_000, 1);
        assert!(run.shrunk.is_none(), "{} ({}): {}", c.function, c.generator, run.shrunk.unwrap());
    }
}
