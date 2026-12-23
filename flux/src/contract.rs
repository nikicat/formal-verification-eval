//! Contract tests: answers on fixed inputs, proved from the specs alone. A
//! weaker spec fails them.
use crate::code::isqrt;
use crate::lower_bound::lower_bound;
use crate::trusted::Slice;
use flux_rs::attrs::*;

defs! {
    use crate::trusted::{at, sorted};
}

#[spec(fn() -> u32[362])]
pub fn isqrt_131072() -> u32 {
    isqrt(131_072)
}

#[spec(fn() -> u32[65535])]
pub fn isqrt_max() -> u32 {
    isqrt(u32::MAX)
}

/// In `[3, 3, 3]`, the lower bound of 3 is the first copy (PR #1 returned a
/// later one).
#[spec(fn(a: &Slice[@s]) -> usize[0]
       requires sorted(s.elems, s.len) && s.len == 3 && at(s.elems, 0) == 3)]
pub fn lower_bound_first_copy(a: &Slice) -> usize {
    lower_bound(a, 3, 0)
}
