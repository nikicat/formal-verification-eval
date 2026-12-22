//! The transcriptions against the shipped code, on random inputs. Run by
//! plain `cargo test`: to stable Rust, Flux's attributes are nothing.
use crate::interval_set::IntervalSet;
use crate::vector::Vector;
use crate::{code, sorted};

/// A linear congruential generator, as in `../../src/tests.rs`.
fn random() -> impl FnMut() -> u32 {
    let mut seed: u32 = 12345;
    move || {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
        seed >> 1 ^ seed << 16
    }
}

#[test]
fn sorted_functions_match_the_shipped_code() {
    let mut next = random();
    for len in 0..100 {
        let mut a: Vec<u32> = (0..len).map(|_| next() % 50).collect();
        a.sort();
        for x in 0..=50 {
            let mut ours = Vector::from_vec(a.clone());
            assert_eq!(
                sorted::lower_bound(&ours, x),
                code::lower_bound(&a, x),
                "{a:?}, {x}"
            );
            let mut shipped = a.clone();
            sorted::insert_sorted(&mut ours, x);
            code::insert_sorted(&mut shipped, x);
            assert_eq!(ours.as_slice(), shipped, "{a:?}, {x}");
        }
    }
}

#[test]
fn interval_set_matches_the_shipped_code() {
    let mut next = random();
    for _ in 0..200 {
        let (mut ours, mut shipped) = (IntervalSet::new(), code::interval_set::IntervalSet::new());
        for _ in 0..50 {
            // Mostly short ranges, so that the sets hold many; some empty.
            let a = next() % 100;
            let b = a + next() % 12;
            let (a, b) = if next() % 10 == 0 { (b, a) } else { (a, b) };
            if next() % 3 == 0 {
                ours.remove_range(a, b);
                shipped.remove_range(a, b);
            } else {
                ours.insert_range(a, b);
                shipped.insert_range(a, b);
            }
            let ranges: Vec<_> = shipped.ranges().iter().map(|r| (r.lo, r.hi)).collect();
            assert_eq!(ours.to_pairs(), ranges);
            let x = next() % 115;
            assert_eq!(ours.contains(x), shipped.contains(x), "{ranges:?}, {x}");
        }
    }
}
