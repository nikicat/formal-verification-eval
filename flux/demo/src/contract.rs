//! A wrong answer that `isqrt`'s spec must reject.
use crate::code::isqrt;
use flux_rs::attrs::*;

#[spec(fn() -> u32[361])]
pub fn isqrt_131072_wrong() -> u32 {
    isqrt(131_072)
}
