//! The pre-verification code of `demo/src/lib.rs`, under the same specs as
//! `verus/lib.rs`. EXPECTED TO FAIL: `make verus-demo` shows one error per
//! bug, the same four that `lean/PlaygroundBuggy/Spec.lean` finds.
use vstd::prelude::*;

verus! {

pub open spec fn sorted(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
}

pub open spec fn is_lower_bound(s: Seq<u32>, x: u32, r: int) -> bool {
    &&& 0 <= r <= s.len()
    &&& forall|i: int| 0 <= i < r ==> s[i] < x
    &&& forall|i: int| r <= i < s.len() ==> x <= s[i]
}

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
        let mid = lo + (hi - lo + 1) / 2; // ✗ `+ 1` overflows for n == u32::MAX
        if mid * mid <= n {               // ✗ overflows once mid > 65535
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

pub fn lower_bound(a: &[u32], x: u32) -> (r: usize)
    requires
        sorted(a@),
    ensures
        is_lower_bound(a@, x, r as int),
{
    let mut lo: usize = 0;
    let mut hi: usize = a.len() - 1; // ✗ underflows on an empty slice
    while lo < hi
        invariant
            lo <= hi <= a.len(),
            sorted(a@),
            forall|i: int| 0 <= i < lo ==> a@[i] < x,
            forall|i: int| hi <= i < a.len() ==> x <= a@[i],
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

} // verus!
