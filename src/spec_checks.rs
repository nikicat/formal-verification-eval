//! Checks on the specs themselves (see lean/Playground/SpecChecks.lean):
//!
//! 1. Uniqueness: each spec allows exactly one answer, so a spec that got
//!    looser would break these lemmas.
//! 2. Spec tests: on concrete inputs, the expected answer meets the spec and
//!    wrong answers (including those of the bugs in demo/ and PR #1) do not.
//! 3. Contract tests: the tests above restate the spec's formula, so they
//!    pass whatever happens to the contract itself. These call the
//!    functions on concrete inputs and prove the exact answer from their
//!    contracts alone. A weakened contract no longer forces the answer, and
//!    a new precondition no longer holds for the input: either way
//!    verification fails (`scripts/spec-mutations.py` measures this).
use super::{is_lower_bound, isqrt, lower_bound, sorted};
use vstd::prelude::*;

verus! {

// ---- Uniqueness ----

/// At most one `r` has `r² ≤ n < (r+1)²`.
pub proof fn isqrt_spec_unique(n: int, r: int, r2: int)
    requires
        0 <= r,
        0 <= r2,
        r * r <= n,
        n < (r + 1) * (r + 1),
        r2 * r2 <= n,
        n < (r2 + 1) * (r2 + 1),
    ensures
        r == r2,
{
    if r < r2 {
        assert((r + 1) * (r + 1) <= r2 * r2) by (nonlinear_arith)
            requires
                0 <= r,
                r + 1 <= r2,
        ;
    } else if r2 < r {
        assert((r2 + 1) * (r2 + 1) <= r * r) by (nonlinear_arith)
            requires
                0 <= r2,
                r2 + 1 <= r,
        ;
    }
}

/// At most one index splits `s` into `< x`, then `>= x`.
pub proof fn is_lower_bound_unique(s: Seq<u32>, x: u32, r: int, r2: int)
    requires
        is_lower_bound(s, x, r),
        is_lower_bound(s, x, r2),
    ensures
        r == r2,
{
    if r < r2 {
        assert(s[r] < x);
    } else if r2 < r {
        assert(s[r2] < x);
    }
}

/// `insert_sorted`'s postcondition determines the resulting vector.
pub proof fn insert_sorted_post_unique(v: Seq<u32>, x: u32, w: Seq<u32>, w2: Seq<u32>)
    requires
        exists|k: int| is_lower_bound(v, x, k) && w == v.insert(k, x),
        exists|k: int| is_lower_bound(v, x, k) && w2 == v.insert(k, x),
    ensures
        w == w2,
{
    let k = choose|k: int| is_lower_bound(v, x, k) && w == v.insert(k, x);
    let k2 = choose|k: int| is_lower_bound(v, x, k) && w2 == v.insert(k, x);
    is_lower_bound_unique(v, x, k, k2);
}

// ---- Spec tests ----

proof fn isqrt_spec_tests() {
    assert(362 * 362 <= 131072 && 131072 < 363 * 363);
    assert(!(363 * 363 <= 131072));
    assert(65535 * 65535 <= 4294967295u32 && 4294967295u32 < 65536 * 65536);
}

proof fn lower_bound_spec_tests() {
    let s = seq![3u32, 3, 3];
    // With duplicates, the answer is the first copy.
    assert(is_lower_bound(s, 3, 0));
    // PR #1 returned a later copy. The spec rejects it: s[0] is not < 3.
    assert(!is_lower_bound(s, 3, 1)) by {
        assert(!(s[0] < 3));
    }
    let t = seq![1u32, 3, 5];
    // The off-by-one in demo/ returned len - 1 when x is above every
    // element. The spec rejects it: t[2] is not >= 9.
    assert(!is_lower_bound(t, 9, 2)) by {
        assert(!(9 <= t[2]));
    }
    assert(is_lower_bound(t, 9, 3));
}

proof fn sorted_spec_tests() {
    let s = seq![1u32, 3, 3, 5];
    assert(sorted(s));
    let t = seq![3u32, 1];
    assert(!sorted(t)) by {
        assert(!(t[0] <= t[1]));
    }
}

/// Inserting 4 into [1, 3, 5] can only give [1, 3, 4, 5].
proof fn insert_sorted_spec_test(w: Seq<u32>)
    requires
        exists|k: int| is_lower_bound(seq![1u32, 3, 5], 4, k) && w == seq![1u32, 3, 5].insert(k, 4),
    ensures
        w == seq![1u32, 3, 4, 5],
{
    let v = seq![1u32, 3, 5];
    assert(is_lower_bound(v, 4, 2));
    assert(v.insert(2, 4) =~= seq![1u32, 3, 4, 5]);
    insert_sorted_post_unique(v, 4, w, v.insert(2, 4));
}

// ---- Contract tests ----

/// `isqrt`'s contract forces `isqrt(131072) == 362`, and `isqrt(u32::MAX)
/// == 65535`, so a precondition that excludes large inputs breaks it too.
fn isqrt_contract_tests() {
    let r = isqrt(131072);
    proof {
        isqrt_spec_unique(131072, r as int, 362);
    }
    assert(r == 362);
    let r = isqrt(u32::MAX);
    proof {
        isqrt_spec_unique(u32::MAX as int, r as int, 65535);
    }
    assert(r == 65535);
}

/// `lower_bound`'s contract forces the first copy among duplicates.
fn lower_bound_contract_test() {
    let a: [u32; 3] = [3, 3, 3];
    let s = a.as_slice();
    assert(s@ =~= seq![3u32, 3, 3]);
    let r = lower_bound(s, 3);
    proof {
        is_lower_bound_unique(s@, 3, r as int, 0);
    }
    assert(r == 0);
}

} // verus!
