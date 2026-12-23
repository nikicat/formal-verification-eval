//! The transcriptions against the shipped code, on random inputs. Run by
//! plain `cargo test`: to stable Rust, Flux's attributes are nothing.
use crate::trusted::Slice;
use crate::{barrett, code, lower_bound};

/// A linear congruential generator, as in `../../src/barrett.rs`.
fn random() -> impl FnMut() -> u32 {
    let mut seed: u32 = 12345;
    move || {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
        seed >> 1 ^ seed << 16
    }
}

#[test]
fn barrett_matches_the_shipped_code() {
    let mut next = random();
    for q in [2, 3, 7, 3329, 8_380_417, 65_537, u32::MAX / 2 + 1, u32::MAX - 1, u32::MAX] {
        let (ours, shipped) = (barrett::Barrett::new(q), code::barrett::Barrett::new(q));
        for x in [0, 1, q - 1, q, u32::MAX].into_iter().chain((0..10_000).map(|_| next())) {
            assert_eq!(ours.reduce(x), shipped.reduce(x), "x = {x}, q = {q}");
        }
    }
}

#[test]
fn lower_bound_matches_the_shipped_code() {
    let mut next = random();
    for len in 0..200 {
        let mut a: Vec<u32> = (0..len).map(|_| next() % 100).collect();
        a.sort();
        for x in 0..=100 {
            assert_eq!(lower_bound::lower_bound(&Slice::new(&a), x, 0), code::lower_bound(&a, x), "{a:?}, {x}");
        }
    }
}
