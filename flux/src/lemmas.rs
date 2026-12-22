//! The arithmetic of Barrett's bound, one nonlinear step per function. Each
//! is proved, by the solver alone; all at once in `reduce`, it ran for over
//! 50 s without an answer. They are calls at run time, but do nothing.
use flux_rs::attrs::*;

/// `x·m` fits in 64 bits.
#[spec(fn(x: u32, q: u32, m: u64) requires 1 < q && m * q <= 4294967296
       ensures x * m <= 4294967295 * 4294967296)]
pub fn product_fits(x: u32, q: u32, m: u64) {}

/// The estimate `k` of the quotient is never too big…
#[spec(fn(x: u32, q: u32, m: u64, k: u32)
       requires 1 < q && m * q <= 4294967296 && k * 4294967296 <= x * m
       ensures k * q <= x)]
pub fn never_too_big(x: u32, q: u32, m: u64, k: u32) {}

/// …and at most one too small.
#[spec(fn(x: u32, q: u32, m: u64, k: u32)
       requires 1 < q && 4294967296 < m * q + q && x * m < k * 4294967296 + 4294967296
       ensures x < k * q + 2 * q)]
pub fn at_most_one_too_small(x: u32, q: u32, m: u64, k: u32) {}

/// The remainder is the only `x - k·q` in `[0, q)`.
#[spec(fn(x: u32, q: u32, k: u32) requires 1 < q && k * q <= x && x < k * q + q
       ensures x % q == x - k * q)]
pub fn remainder_unique(x: u32, q: u32, k: u32) {}
