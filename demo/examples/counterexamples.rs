//! Inputs the unit tests never tried, taken from the goals Lean could not prove.
use playground_buggy::{isqrt, lower_bound};
use std::panic::catch_unwind;

fn main() {
    for n in [131_072u32, u32::MAX] {
        println!("isqrt({n}) = {:?}", catch_unwind(|| isqrt(n)).map_err(|_| "panic"));
    }
    println!("lower_bound([1,3,5], 9) = {:?} (want 3)", lower_bound(&[1, 3, 5], 9));
    println!("lower_bound([], 1) = {:?}", catch_unwind(|| lower_bound(&[], 1)).map_err(|_| "panic"));
}
