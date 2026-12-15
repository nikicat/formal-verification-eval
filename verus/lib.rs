//! The functions of `src/lib.rs`, verified with Verus instead of Aeneas + Lean.
//!
//! Verus checks Rust code written inside `verus! { ... }`: specs
//! (`requires`/`ensures`), loop invariants and proof hints are written on the
//! code itself, and Z3 discharges the resulting verification conditions.
//! The bodies below are the same as in `src/lib.rs`; the specs are the same
//! as in `lean/Playground/Spec.lean`.
use vstd::prelude::*;

pub mod concurrent;
pub mod spec_checks;
pub mod interval_set;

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
pub fn isqrt(n: u32) -> (r: u32)
    ensures
        r * r <= n,
        n < (r + 1) * (r + 1),
{
    let mut lo: u32 = 0;
    let mut hi: u32 = n;
    assert(n < (n + 1) * (n + 1)) by (nonlinear_arith);
    while lo < hi
        invariant
            lo <= hi <= n,
            lo * lo <= n,
            n < (hi + 1) * (hi + 1),
        decreases hi - lo,
    {
        let mid = hi - (hi - lo) / 2;
        if mid <= n / mid {
            assert(mid * mid <= n) by (nonlinear_arith)
                requires mid <= n / mid, mid > 0;
            lo = mid;
        } else {
            assert(n < mid * mid) by (nonlinear_arith)
                requires mid > n / mid, mid > 0;
            hi = mid - 1;
        }
    }
    lo
}

/// Index of the first element `>= x` in a sorted slice, or `a.len()`.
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

/// Inserts `x` into the sorted vector `v`, keeping it sorted.
pub fn insert_sorted(v: &mut Vec<u32>, x: u32)
    requires
        sorted(old(v)@),
        old(v).len() < usize::MAX,
    ensures
        exists|k: int| is_lower_bound(old(v)@, x, k) && final(v)@ == old(v)@.insert(k, x),
        sorted(final(v)@),
{
    let pos = lower_bound(v.as_slice(), x);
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
        let prev = v[i - 1];
        v.set(i, prev);
        i -= 1;
    }
    v.set(pos, x);
    assert(v@ =~= old(v)@.insert(pos as int, x));
}

} // verus!
