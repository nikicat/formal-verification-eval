//! Small algorithms written in the Rust subset that Aeneas can translate to
//! Lean: plain loops, slices and integers; no iterators, closures or traits.
//!
//! The pre-verification version of `../src/lib.rs`. Both functions contain
//! bugs that the unit tests below do not catch; the Lean proof attempt in
//! `lean/PlaygroundBuggy/Spec.lean` is what catches them. The buggy
//! `IntervalSet` is in `interval_set.rs`, buggy
//! Barrett and Montgomery reductions in `barrett.rs` and `montgomery.rs`, and
//! a buggy binary search tree in `bst.rs`.

pub mod barrett;
pub mod bst;
pub mod interval_set;
pub mod montgomery;

/// Integer square root: the largest `r` with `r * r <= n`.
///
/// BUG (safety): `mid * mid` overflows `u32` once `mid > 65535`, which happens
/// for any `n >= 131072`. In a debug build that panics; in a release build
/// it wraps silently and returns a wrong answer.
///
/// Not planted, found by the proof: `hi - lo + 1` overflows too, when
/// `n == u32::MAX` (first iteration: `lo = 0`, `hi = n`).
pub fn isqrt(n: u32) -> u32 {
    let mut lo: u32 = 0;
    let mut hi: u32 = n;
    while lo < hi {
        let mid = lo + (hi - lo + 1) / 2;
        if mid * mid <= n {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

/// Index of the first element `>= x` in a sorted slice, or `a.len()` if
/// every element is `< x`.
///
/// BUG (functional): `hi` starts at `a.len() - 1` instead of `a.len()`,
/// so when `x` is larger than every element the result is `len - 1`, not
/// `len`. (It also underflows on an empty slice.)
pub fn lower_bound(a: &[u32], x: u32) -> usize {
    let mut lo: usize = 0;
    let mut hi: usize = a.len() - 1;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn isqrt_small() {
        for n in 0..10_000u32 {
            let r = isqrt(n);
            assert!(r * r <= n && (r + 1) * (r + 1) > n, "n={n} r={r}");
        }
    }

    #[test]
    fn lower_bound_typical() {
        let a = [1, 3, 3, 5, 8, 13];
        assert_eq!(lower_bound(&a, 0), 0);
        assert_eq!(lower_bound(&a, 3), 1);
        assert_eq!(lower_bound(&a, 4), 3);
        assert_eq!(lower_bound(&a, 13), 5);
    }
}
