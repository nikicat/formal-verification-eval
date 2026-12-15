//! Inputs the unit tests never tried, taken from the goals Lean could not prove.
use playground_buggy::barrett::Barrett;
use playground_buggy::bst::Bst;
use playground_buggy::interval_set::IntervalSet;
use playground_buggy::montgomery::Montgomery;
use playground_buggy::{isqrt, lower_bound};
use std::panic::catch_unwind;

fn main() {
    for n in [131_072u32, u32::MAX] {
        println!("isqrt({n}) = {:?}", catch_unwind(|| isqrt(n)).map_err(|_| "panic"));
    }
    println!("lower_bound([1,3,5], 9) = {:?} (want 3)", lower_bound(&[1, 3, 5], 9));
    println!("lower_bound([], 1) = {:?}", catch_unwind(|| lower_bound(&[], 1)).map_err(|_| "panic"));
    let mut s = IntervalSet::<u32>::new();
    s.insert_range(5, 10);
    s.insert_range(0, 5);
    let r: Vec<_> = s.ranges().iter().map(|r| (r.lo, r.hi)).collect();
    println!("insert [5, 10) then [0, 5): ranges {r:?} (want [(0, 10)]), contains(5) = {}", s.contains(5));
    let b = Barrett::new(3329);
    let x = 2_173_836;
    println!("Barrett(3329).reduce({x}) = {:?} (want {})", catch_unwind(|| b.reduce(x)).map_err(|_| "panic"), x % 3329);
    println!("Montgomery(3).reduce(1) = {} (want 1: 1·2³² ≡ 1 mod 3)", Montgomery::new(3).reduce(1));
    let mut t = Bst::new();
    let first = t.insert(7);
    println!("Bst: insert(7) = {first}, insert(7) again = {} (want false)", t.insert(7));
}
