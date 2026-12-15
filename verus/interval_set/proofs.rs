//! The proofs for `interval_set.rs`: the helper specs that its private
//! contracts and loop invariants use, and the lemmas its `proof` blocks call.
use super::{mem, valid, Range};
use vstd::prelude::*;

verus! {

/// `r` is the index of the first range with `hi >= x` (or `s.len()`).
pub open spec fn is_first_ending(s: Seq<Range>, x: int, r: int) -> bool {
    &&& 0 <= r <= s.len()
    &&& forall|k: int| 0 <= k < r ==> #[trigger] s[k].hi < x
    &&& forall|k: int| r <= k < s.len() ==> x <= #[trigger] s[k].hi
}

/// `x` is in one of the ranges `s[i..j]`.
#[verifier::opaque]
pub open spec fn mem_between(s: Seq<Range>, i: int, j: int, x: int) -> bool {
    exists|k: int| i <= k < j && #[trigger] s[k].lo <= x < s[k].hi
}

/// `[lo, hi)` is exactly `[a, b)` together with the ranges `s[i..j]`.
pub open spec fn covers(s: Seq<Range>, i: int, j: int, a: int, b: int, lo: int, hi: int) -> bool {
    forall|x: int| (lo <= x < hi) <==> ((a <= x < b) || #[trigger] mem_between(s, i, j, x))
}

/// The invariant of the merge loop in `merge_from`.
pub open spec fn merge_inv(s: Seq<Range>, i: int, j: int, a: int, b: int, lo: int, hi: int) -> bool {
    &&& valid(s)
    &&& is_first_ending(s, a, i)
    &&& i <= j <= s.len()
    &&& lo <= a < b <= hi
    // lo is a, or the start of the merged range i.
    &&& lo == a || (j > i && lo == s[i].lo)
    // hi is b, or the end of a merged range.
    &&& hi == b || exists|k: int| i <= k < j && hi == #[trigger] s[k].hi
    &&& covers(s, i, j, a, b, lo, hi)
}

/// The ranges after replacing `s[i..j]` by `r`.
pub open spec fn spliced(s: Seq<Range>, i: int, j: int, r: Range) -> Seq<Range> {
    s.subrange(0, i).push(r) + s.subrange(j, s.len() as int)
}

/// In a valid sequence, every range ends before any later one starts.
pub proof fn lemma_valid_ordered(s: Seq<Range>, i: int, j: int)
    requires
        valid(s),
        0 <= i < j < s.len(),
    ensures
        s[i].hi < s[j].lo,
    decreases j - i,
{
    if j > i + 1 {
        lemma_valid_ordered(s, i, j - 1);
        assert(s[j - 1].lo < s[j - 1].hi);
        assert(s[j - 1].hi < s[j].lo);
    }
}

/// Binary search: `s[mid]` ends before `x`, so every earlier range does.
pub proof fn lemma_ends_before(s: Seq<Range>, mid: int, x: int)
    requires
        valid(s),
        0 <= mid < s.len(),
        s[mid].hi < x,
    ensures
        forall|k: int| 0 <= k <= mid ==> #[trigger] s[k].hi < x,
{
    assert forall|k: int| 0 <= k <= mid implies #[trigger] s[k].hi < x by {
        if k < mid {
            lemma_valid_ordered(s, k, mid);
        }
    }
}

/// Binary search: `s[mid]` ends at or after `x`, so every later range does.
pub proof fn lemma_ends_after(s: Seq<Range>, mid: int, x: int)
    requires
        valid(s),
        0 <= mid < s.len(),
        x <= s[mid].hi,
    ensures
        forall|k: int| mid <= k < s.len() ==> x <= #[trigger] s[k].hi,
{
    assert forall|k: int| mid <= k < s.len() implies x <= #[trigger] s[k].hi by {
        if k > mid {
            lemma_valid_ordered(s, mid, k);
        }
    }
}

/// Only `s[i]` can contain `x`: earlier ranges end before `x`, later ones
/// start after `s[i].hi >= x`.
pub proof fn lemma_only_candidate(s: Seq<Range>, i: int, x: int)
    requires
        valid(s),
        is_first_ending(s, x, i),
    ensures
        mem(s, x) <==> (i < s.len() && s[i].lo <= x < s[i].hi),
{
    reveal(mem);
    if mem(s, x) {
        let k = choose|k: int| 0 <= k < s.len() && #[trigger] s[k].lo <= x < s[k].hi;
        if k > i {
            lemma_valid_ordered(s, i, k);
        }
    }
}

/// The merge loop starts with `[a, b)` and no ranges merged.
pub proof fn lemma_merge_start(s: Seq<Range>, i: int, a: int, b: int)
    requires
        valid(s),
        a < b,
        is_first_ending(s, a, i),
    ensures
        merge_inv(s, i, i, a, b, a, b),
{
    reveal(mem_between);
}

/// One merge step: `s[j]` overlaps or touches `[lo, hi)`, and their union is
/// `[min(lo, s[j].lo), max(hi, s[j].hi))`.
pub proof fn lemma_merge_step(s: Seq<Range>, i: int, j: int, a: int, b: int, lo: int, hi: int)
    requires
        merge_inv(s, i, j, a, b, lo, hi),
        j < s.len(),
        s[j].lo <= b,
    ensures
        merge_inv(
            s,
            i,
            j + 1,
            a,
            b,
            if s[j].lo < lo { s[j].lo as int } else { lo },
            if s[j].hi > hi { s[j].hi as int } else { hi },
        ),
{
    let r = s[j];
    let lo2 = if r.lo < lo { r.lo as int } else { lo };
    let hi2 = if r.hi > hi { r.hi as int } else { hi };
    if j > i {
        lemma_valid_ordered(s, i, j);
    }
    // r.lo <= b <= hi and lo <= a <= r.hi.
    assert(r.lo <= hi && lo <= r.hi);
    assert forall|x: int| (lo2 <= x < hi2) <==> ((a <= x < b) || #[trigger] mem_between(s, i, j + 1, x)) by {
        lemma_mem_between_step(s, i, j, x);
    }
    if hi2 != r.hi && hi2 != b {
        let k = choose|k: int| i <= k < j && hi == #[trigger] s[k].hi;
        assert(i <= k < j + 1 && hi2 == s[k].hi);
    }
    if hi2 == r.hi {
        assert(i <= j < j + 1 && hi2 == s[j].hi);
    }
}

/// When the merge loop stops, the merged range is separated from both
/// neighbours.
pub proof fn lemma_merge_end(s: Seq<Range>, i: int, j: int, a: int, b: int, lo: int, hi: int)
    requires
        merge_inv(s, i, j, a, b, lo, hi),
        !(j < s.len() && s[j].lo <= b),
    ensures
        i > 0 ==> s[i - 1].hi < lo,
        j < s.len() ==> hi < s[j].lo,
{
    if j < s.len() && hi != b {
        let k = choose|k: int| i <= k < j && hi == #[trigger] s[k].hi;
        lemma_valid_ordered(s, k, j);
    }
}

/// `mem_between` over `[i, j + 1)` is `mem_between` over `[i, j)` or `s[j]`.
pub proof fn lemma_mem_between_step(s: Seq<Range>, i: int, j: int, x: int)
    requires
        0 <= i <= j < s.len(),
    ensures
        mem_between(s, i, j + 1, x) <==> (mem_between(s, i, j, x) || (s[j].lo <= x < s[j].hi)),
{
    reveal(mem_between);
    if mem_between(s, i, j, x) {
        let k = choose|k: int| i <= k < j && #[trigger] s[k].lo <= x < s[k].hi;
        assert(i <= k < j + 1 && s[k].lo <= x < s[k].hi);
    }
    if s[j].lo <= x < s[j].hi {
        assert(i <= j < j + 1 && s[j].lo <= x < s[j].hi);
    }
    if mem_between(s, i, j + 1, x) {
        let k = choose|k: int| i <= k < j + 1 && #[trigger] s[k].lo <= x < s[k].hi;
        if k < j {
            assert(i <= k < j && s[k].lo <= x < s[k].hi);
        }
    }
}

/// Replacing `s[i..j]` by the merged range `r` keeps the set valid, and adds
/// exactly the values of `[a, b)`.
pub proof fn lemma_splice(s: Seq<Range>, i: int, j: int, a: int, b: int, r: Range)
    requires
        valid(s),
        0 <= i <= j <= s.len(),
        r.lo <= a < b <= r.hi,
        i > 0 ==> s[i - 1].hi < r.lo,
        j < s.len() ==> r.hi < s[j].lo,
        covers(s, i, j, a, b, r.lo as int, r.hi as int),
    ensures
        valid(spliced(s, i, j, r)),
        forall|x: int| #[trigger] mem(spliced(s, i, j, r), x) <==> (mem(s, x) || (a <= x < b)),
{
    lemma_splice_valid(s, i, j, r);
    assert forall|x: int| #[trigger] mem(spliced(s, i, j, r), x) <==> (mem(s, x) || (a <= x < b)) by {
        lemma_splice_mem(s, i, j, a, b, r, x);
    }
}

proof fn lemma_spliced_index(s: Seq<Range>, i: int, j: int, r: Range, p: int)
    requires
        0 <= i <= j <= s.len(),
        0 <= p < i + 1 + s.len() - j,
    ensures
        spliced(s, i, j, r).len() == i + 1 + s.len() - j,
        spliced(s, i, j, r)[p] == if p < i { s[p] } else if p == i { r } else { s[p - i - 1 + j] },
{
}

proof fn lemma_splice_valid(s: Seq<Range>, i: int, j: int, r: Range)
    requires
        valid(s),
        0 <= i <= j <= s.len(),
        r.lo < r.hi,
        i > 0 ==> s[i - 1].hi < r.lo,
        j < s.len() ==> r.hi < s[j].lo,
    ensures
        valid(spliced(s, i, j, r)),
{
    let t = spliced(s, i, j, r);
    assert forall|p: int| #![trigger t[p]] 0 <= p < t.len() implies t[p].lo < t[p].hi by {
        lemma_spliced_index(s, i, j, r, p);
    }
    assert forall|p: int| #![trigger t[p]] 0 <= p < t.len() - 1 implies t[p].hi < t[p + 1].lo by {
        lemma_spliced_index(s, i, j, r, p);
        lemma_spliced_index(s, i, j, r, p + 1);
    }
}

proof fn lemma_splice_mem(s: Seq<Range>, i: int, j: int, a: int, b: int, r: Range, x: int)
    requires
        valid(s),
        0 <= i <= j <= s.len(),
        r.lo <= a < b <= r.hi,
        (r.lo <= x < r.hi) <==> ((a <= x < b) || mem_between(s, i, j, x)),
    ensures
        mem(spliced(s, i, j, r), x) <==> (mem(s, x) || (a <= x < b)),
{
    reveal(mem);
    reveal(mem_between);
    let t = spliced(s, i, j, r);
    if mem(t, x) {
        let p = choose|p: int| 0 <= p < t.len() && #[trigger] t[p].lo <= x < t[p].hi;
        lemma_spliced_index(s, i, j, r, p);
        if p < i {
            assert(s[p].lo <= x < s[p].hi);
        } else if p == i {
            if !(a <= x < b) {
                let k = choose|k: int| i <= k < j && #[trigger] s[k].lo <= x < s[k].hi;
                assert(s[k].lo <= x < s[k].hi);
            }
        } else {
            assert(s[p - i - 1 + j].lo <= x < s[p - i - 1 + j].hi);
        }
    }
    if mem(s, x) {
        let q = choose|q: int| 0 <= q < s.len() && #[trigger] s[q].lo <= x < s[q].hi;
        if q < i {
            lemma_spliced_index(s, i, j, r, q);
            assert(t[q].lo <= x < t[q].hi);
        } else if q < j {
            assert(i <= q < j && s[q].lo <= x < s[q].hi);
            lemma_spliced_index(s, i, j, r, i);
            assert(t[i].lo <= x < t[i].hi);
        } else {
            lemma_spliced_index(s, i, j, r, q - j + i + 1);
            assert(t[q - j + i + 1].lo <= x < t[q - j + i + 1].hi);
        }
    }
    if a <= x < b {
        lemma_spliced_index(s, i, j, r, i);
        assert(t[i].lo <= x < t[i].hi);
    }
}

} // verus!
