//! Small algorithms written in the Rust subset that Aeneas can translate to
//! Lean: plain loops, slices and integers; no iterators, closures or traits.
//!
//! `lean/Playground/Spec.lean` proves the functions correct for every
//! input. The pre-proof versions, with the bugs the proofs found, are in
//! `demo/src/lib.rs`.
//!
//! Verus proves the same specs on this file, as on `interval_set.rs`: the
//! contracts, loop invariants and proof hints inside `verus! { ... }` are
//! erased in a normal build, so `cargo` and Aeneas see plain Rust. The
//! spec checks and the threaded sample are Verus only.

use vstd::prelude::*;

pub mod barrett;
pub mod bst;
pub mod interval_set;
pub mod montgomery;

// Verus only: compiled by Verus, not by cargo or Aeneas.
#[cfg(verus_keep_ghost)]
pub mod concurrent;
#[cfg(verus_keep_ghost)]
pub mod spec_checks;

verus! {

/// `s` is sorted in non-decreasing order.
pub open spec fn sorted(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
}

/// `r` splits `s` into elements `< x`, then elements `>= x`.
pub open spec fn is_lower_bound(s: Seq<u32>, x: u32, r: int) -> bool {
    &&& 0 <= r <= s.len()
    &&& forall|i: int| 0 <= i < r ==> s[i] < x
    &&& forall|i: int| r <= i < s.len() ==> x <= s[i]
}

/// Integer square root: the largest `r` with `r * r <= n`.
///
/// Overflow-free: `mid` is the upper midpoint computed as `hi - (hi - lo) / 2`
/// rather than `lo + (hi - lo + 1) / 2` (whose `+ 1` overflows when
/// `n == u32::MAX`), and `mid <= n / mid` replaces `mid * mid <= n` (which
/// overflows once `mid > 65535`). `mid > lo >= 0`, so the division is safe.
pub fn isqrt(n: u32) -> (r: u32)
    ensures
        r * r <= n,
        n < (r + 1) * (r + 1),
{
    let mut lo: u32 = 0;
    let mut hi: u32 = n;
    proof { assert(n < (n + 1) * (n + 1)) by (nonlinear_arith); }
    while lo < hi
        invariant
            lo <= hi <= n,
            lo * lo <= n,
            n < (hi + 1) * (hi + 1),
        decreases hi - lo,
    {
        let mid = hi - (hi - lo) / 2;
        if mid <= n / mid {
            proof { assert(mid * mid <= n) by (nonlinear_arith) requires mid <= n / mid, mid > 0; }
            lo = mid;
        } else {
            proof { assert(n < mid * mid) by (nonlinear_arith) requires mid > n / mid, mid > 0; }
            hi = mid - 1;
        }
    }
    lo
}

/// Index of the first element `>= x` in a sorted slice, or `a.len()` if
/// every element is `< x`.
/// The search range is the half-open `[lo, hi)`, so `hi` starts at `a.len()`:
/// `len` itself is a possible answer.
pub fn lower_bound(a: &[u32], x: u32) -> (r: usize)
    requires
        sorted(a@),
    ensures
        is_lower_bound(a@, x, r as int),
{
    let mut lo: usize = 0;
    let mut hi: usize = a.len();
    while lo < hi
        invariant
            lo <= hi <= a.len(),
            sorted(a@),
            forall|i: int| 0 <= i < lo ==> a@[i] < x,
            forall|i: int| hi <= i < a.len() ==> x <= a@[i],
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let v = a[mid];
        // Exact hit, and the first one: everything before `mid` is `< x`.
        // With duplicates an earlier copy may exist; keep narrowing then.
        if v == x && (mid == 0 || a[mid - 1] < x) {
            return mid;
        }
        if v < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Inserts `x` into the sorted vector `v`, keeping it sorted. `x` goes
/// before any elements equal to it (at `lower_bound(v, x)`).
///
/// Shifts the tail right by hand instead of calling `Vec::insert`: Aeneas's
/// model of `Vec::insert` rejects `index == len`, which Rust allows, so a
/// call that inserts at the end could not be proved panic-free.
pub fn insert_sorted(v: &mut Vec<u32>, x: u32)
    requires
        sorted(old(v)@),
        old(v).len() < usize::MAX,
    ensures
        exists|k: int| is_lower_bound(old(v)@, x, k) && final(v)@ == old(v)@.insert(k, x),
        sorted(final(v)@),
{
    let pos = lower_bound(v, x);
    v.push(x);
    let mut i = v.len() - 1;
    while i > pos
        invariant
            pos <= i < v.len(),
            v.len() == old(v).len() + 1,
            forall|j: int| 0 <= j < i ==> v@[j] == old(v)@[j],
            forall|j: int| i < j < v.len() ==> v@[j] == old(v)@[j - 1],
        decreases i,
    {
        v[i] = v[i - 1];
        i -= 1;
    }
    v[pos] = x;
    proof { assert(v@ =~= old(v)@.insert(pos as int, x)); }
}

} // verus!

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

    // Regression cases, taken from the goals the Lean proofs could not close
    // on the buggy version (see demo/).
    #[test]
    fn isqrt_large() {
        assert_eq!(isqrt(131_072), 362);
        assert_eq!(isqrt(u32::MAX), 65_535);
    }

    #[test]
    fn lower_bound_edges() {
        assert_eq!(lower_bound(&[1, 3, 5], 9), 3);
        assert_eq!(lower_bound(&[], 1), 0);
    }

    #[test]
    fn lower_bound_exact_hits() {
        let a: Vec<u32> = (0..1000).map(|i| i * 2).collect();
        for (i, &x) in a.iter().enumerate() {
            assert_eq!(lower_bound(&a, x), i);
        }
        // Misses still land on the insertion point.
        assert_eq!(lower_bound(&a, 7), 4);
        assert_eq!(lower_bound(&a, 5000), 1000);
    }

    #[test]
    fn lower_bound_duplicates_return_first() {
        assert_eq!(lower_bound(&[3, 3, 3], 3), 0);
        // Every run length and position: the answer is the first copy.
        for n in 1..=8 {
            for start in 0..=4 {
                let a: Vec<u32> = (0..start).chain(std::iter::repeat_n(10, n)).chain(20..23).collect();
                assert_eq!(lower_bound(&a, 10), start as usize, "{a:?}");
            }
        }
    }

    #[test]
    fn insert_sorted_keeps_order() {
        let mut v = Vec::new();
        for x in [5, 1, 4, 1, 9, 2, 6] {
            insert_sorted(&mut v, x);
        }
        assert_eq!(v, [1, 1, 2, 4, 5, 6, 9]);
    }
}
