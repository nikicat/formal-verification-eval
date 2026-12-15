//! The proofs for `interval_set.rs`: the helper
//! specs that its private contracts and loop invariants use, and the lemmas
//! its `proof` blocks call.
use super::order::*;
use super::{in_range, mem, valid};
use super::Range;
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;

verus! {

broadcast use group_order;

/// An empty range `[a, b)`, `b <= a`, holds nothing.
pub proof fn lemma_empty_range<T: Ord>(a: T, b: T)
    requires
        obeys_cmp::<T>(),
        !lt(a, b),
    ensures
        forall|x: T| !#[trigger] in_range(Range { lo: a, hi: b }, x),
{
}

/// `r` is the index of the first range with `hi >= x` (or `s.len()`).
pub open spec fn is_first_ending<T: Ord>(s: Seq<Range<T>>, x: T, r: int) -> bool {
    &&& 0 <= r <= s.len()
    &&& forall|k: int| 0 <= k < r ==> lt(#[trigger] s[k].hi, x)
    &&& forall|k: int| r <= k < s.len() ==> le(x, #[trigger] s[k].hi)
}

/// `x` is in one of the ranges `s[i..j]`.
#[verifier::opaque]
pub open spec fn mem_between<T: Ord>(s: Seq<Range<T>>, i: int, j: int, x: T) -> bool {
    exists|k: int| i <= k < j && #[trigger] in_range(s[k], x)
}

/// `[lo, hi)` is exactly `[a, b)` together with the ranges `s[i..j]`.
pub open spec fn covers<T: Ord>(s: Seq<Range<T>>, i: int, j: int, a: T, b: T, lo: T, hi: T) -> bool {
    forall|x: T|
        #[trigger] in_range(Range { lo, hi }, x) <==> (in_range(Range { lo: a, hi: b }, x)
            || mem_between(s, i, j, x))
}

/// The invariant of the merge loop in `merge_from`.
pub open spec fn merge_inv<T: Ord>(s: Seq<Range<T>>, i: int, j: int, a: T, b: T, lo: T, hi: T) -> bool {
    &&& obeys_cmp::<T>()
    &&& valid(s)
    &&& is_first_ending(s, a, i)
    &&& i <= j <= s.len()
    &&& le(lo, a) && lt(a, b) && le(b, hi)
    // lo is a, or the start of the merged range i.
    &&& lo == a || (j > i && lo == s[i].lo)
    // hi is b, or the end of a merged range.
    &&& hi == b || exists|k: int| i <= k < j && hi == #[trigger] s[k].hi
    &&& covers(s, i, j, a, b, lo, hi)
}

/// The ranges after replacing `s[i..j]` by `r`.
pub open spec fn spliced<T>(s: Seq<Range<T>>, i: int, j: int, r: Range<T>) -> Seq<Range<T>> {
    s.subrange(0, i).push(r) + s.subrange(j, s.len() as int)
}

/// In a valid sequence, every range ends before any later one starts.
pub proof fn lemma_valid_ordered<T: Ord>(s: Seq<Range<T>>, i: int, j: int)
    requires
        obeys_cmp::<T>(),
        valid(s),
        0 <= i < j < s.len(),
    ensures
        lt(s[i].hi, s[j].lo),
    decreases j - i,
{
    if j > i + 1 {
        lemma_valid_ordered(s, i, j - 1);
        assert(lt(s[j - 1].lo, s[j - 1].hi));
        assert(lt(s[j - 1].hi, s[j].lo));
    }
}

/// Binary search: `s[mid]` ends before `x`, so every earlier range does.
pub proof fn lemma_ends_before<T: Ord>(s: Seq<Range<T>>, mid: int, x: T)
    requires
        obeys_cmp::<T>(),
        valid(s),
        0 <= mid < s.len(),
        lt(s[mid].hi, x),
    ensures
        forall|k: int| 0 <= k <= mid ==> lt(#[trigger] s[k].hi, x),
{
    assert forall|k: int| 0 <= k <= mid implies lt(#[trigger] s[k].hi, x) by {
        if k < mid {
            lemma_valid_ordered(s, k, mid);
            assert(lt(s[mid].lo, s[mid].hi));
        }
    }
}

/// Binary search: `s[mid]` ends at or after `x`, so every later range does.
pub proof fn lemma_ends_after<T: Ord>(s: Seq<Range<T>>, mid: int, x: T)
    requires
        obeys_cmp::<T>(),
        valid(s),
        0 <= mid < s.len(),
        le(x, s[mid].hi),
    ensures
        forall|k: int| mid <= k < s.len() ==> le(x, #[trigger] s[k].hi),
{
    assert forall|k: int| mid <= k < s.len() implies le(x, #[trigger] s[k].hi) by {
        if k > mid {
            lemma_valid_ordered(s, mid, k);
            assert(lt(s[k].lo, s[k].hi));
        }
    }
}

/// Only `s[i]` can contain `x`: earlier ranges end before `x`, later ones
/// start after `s[i].hi >= x`.
pub proof fn lemma_only_candidate<T: Ord>(s: Seq<Range<T>>, i: int, x: T)
    requires
        obeys_cmp::<T>(),
        valid(s),
        is_first_ending(s, x, i),
    ensures
        mem(s, x) <==> (i < s.len() && in_range(s[i], x)),
{
    reveal(mem);
    if mem(s, x) {
        let k = choose|k: int| 0 <= k < s.len() && #[trigger] in_range(s[k], x);
        if k > i {
            lemma_valid_ordered(s, i, k);
        }
        if k < i {
            assert(lt(s[k].hi, x));
        }
    }
    if i < s.len() && in_range(s[i], x) {
        assert(0 <= i < s.len() && in_range(s[i], x));
    }
}

/// The merge loop starts with `[a, b)` and no ranges merged.
pub proof fn lemma_merge_start<T: Ord>(s: Seq<Range<T>>, i: int, a: T, b: T)
    requires
        obeys_cmp::<T>(),
        valid(s),
        lt(a, b),
        is_first_ending(s, a, i),
    ensures
        merge_inv(s, i, i, a, b, a, b),
{
    reveal(mem_between);
}

/// One merge step: `s[j]` overlaps or touches `[lo, hi)`, and their union is
/// `[min(lo, s[j].lo), max(hi, s[j].hi))`.
pub proof fn lemma_merge_step<T: Ord>(s: Seq<Range<T>>, i: int, j: int, a: T, b: T, lo: T, hi: T)
    requires
        merge_inv(s, i, j, a, b, lo, hi),
        j < s.len(),
        le(s[j].lo, b),
    ensures
        merge_inv(
            s,
            i,
            j + 1,
            a,
            b,
            if lt(s[j].lo, lo) { s[j].lo } else { lo },
            if lt(hi, s[j].hi) { s[j].hi } else { hi },
        ),
{
    let r = s[j];
    let lo2 = if lt(r.lo, lo) { r.lo } else { lo };
    let hi2 = if lt(hi, r.hi) { r.hi } else { hi };
    if j > i {
        lemma_valid_ordered(s, i, j);
    }
    // r.lo <= b <= hi and lo <= a <= r.hi: r overlaps or touches [lo, hi).
    assert(le(a, r.hi));
    assert(le(r.lo, hi));
    assert(le(lo, r.hi));
    assert forall|x: T|
        #[trigger] in_range(Range { lo: lo2, hi: hi2 }, x) <==> (in_range(Range { lo: a, hi: b }, x)
            || mem_between(s, i, j + 1, x)) by {
        lemma_mem_between_step(s, i, j, x);
        assert(in_range(Range { lo, hi }, x) <==> (in_range(Range { lo: a, hi: b }, x)
            || mem_between(s, i, j, x)));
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
pub proof fn lemma_merge_end<T: Ord>(s: Seq<Range<T>>, i: int, j: int, a: T, b: T, lo: T, hi: T)
    requires
        merge_inv(s, i, j, a, b, lo, hi),
        !(j < s.len() && le(s[j].lo, b)),
    ensures
        i > 0 ==> lt(s[i - 1].hi, lo),
        j < s.len() ==> lt(hi, s[j].lo),
{
    if i > 0 {
        assert(lt(s[i - 1].hi, a));
        if lo != a {
            lemma_valid_ordered(s, i - 1, i);
        }
    }
    if j < s.len() && hi != b {
        let k = choose|k: int| i <= k < j && hi == #[trigger] s[k].hi;
        lemma_valid_ordered(s, k, j);
    }
}

/// `mem_between` over `[i, j + 1)` is `mem_between` over `[i, j)` or `s[j]`.
pub proof fn lemma_mem_between_step<T: Ord>(s: Seq<Range<T>>, i: int, j: int, x: T)
    requires
        0 <= i <= j < s.len(),
    ensures
        mem_between(s, i, j + 1, x) <==> (mem_between(s, i, j, x) || in_range(s[j], x)),
{
    reveal(mem_between);
    if mem_between(s, i, j, x) {
        let k = choose|k: int| i <= k < j && #[trigger] in_range(s[k], x);
        assert(i <= k < j + 1 && in_range(s[k], x));
    }
    if in_range(s[j], x) {
        assert(i <= j < j + 1 && in_range(s[j], x));
    }
    if mem_between(s, i, j + 1, x) {
        let k = choose|k: int| i <= k < j + 1 && #[trigger] in_range(s[k], x);
        if k < j {
            assert(i <= k < j && in_range(s[k], x));
        }
    }
}

/// Replacing `s[i..j]` by the merged range `r` keeps the set valid, and adds
/// exactly the values of `[a, b)`.
pub proof fn lemma_splice<T: Ord>(s: Seq<Range<T>>, i: int, j: int, a: T, b: T, r: Range<T>)
    requires
        obeys_cmp::<T>(),
        valid(s),
        0 <= i <= j <= s.len(),
        le(r.lo, a) && lt(a, b) && le(b, r.hi),
        i > 0 ==> lt(s[i - 1].hi, r.lo),
        j < s.len() ==> lt(r.hi, s[j].lo),
        covers(s, i, j, a, b, r.lo, r.hi),
    ensures
        valid(spliced(s, i, j, r)),
        forall|x: T|
            #[trigger] mem(spliced(s, i, j, r), x) <==> (mem(s, x) || in_range(Range { lo: a, hi: b }, x)),
{
    lemma_splice_valid(s, i, j, r);
    assert forall|x: T|
        #[trigger] mem(spliced(s, i, j, r), x) <==> (mem(s, x) || in_range(Range { lo: a, hi: b }, x)) by {
        assert(in_range(Range { lo: r.lo, hi: r.hi }, x) <==> (in_range(Range { lo: a, hi: b }, x)
            || mem_between(s, i, j, x)));
        lemma_splice_mem(s, i, j, a, b, r, x);
    }
}

proof fn lemma_spliced_index<T>(s: Seq<Range<T>>, i: int, j: int, r: Range<T>, p: int)
    requires
        0 <= i <= j <= s.len(),
        0 <= p < i + 1 + s.len() - j,
    ensures
        spliced(s, i, j, r).len() == i + 1 + s.len() - j,
        spliced(s, i, j, r)[p] == if p < i { s[p] } else if p == i { r } else { s[p - i - 1 + j] },
{
}

proof fn lemma_splice_valid<T: Ord>(s: Seq<Range<T>>, i: int, j: int, r: Range<T>)
    requires
        obeys_cmp::<T>(),
        valid(s),
        0 <= i <= j <= s.len(),
        lt(r.lo, r.hi),
        i > 0 ==> lt(s[i - 1].hi, r.lo),
        j < s.len() ==> lt(r.hi, s[j].lo),
    ensures
        valid(spliced(s, i, j, r)),
{
    let t = spliced(s, i, j, r);
    assert forall|p: int| #![trigger t[p]] 0 <= p < t.len() implies lt(t[p].lo, t[p].hi) by {
        lemma_spliced_index(s, i, j, r, p);
    }
    assert forall|p: int| #![trigger t[p]] 0 <= p < t.len() - 1 implies lt(t[p].hi, t[p + 1].lo) by {
        lemma_spliced_index(s, i, j, r, p);
        lemma_spliced_index(s, i, j, r, p + 1);
    }
}

proof fn lemma_splice_mem<T: Ord>(s: Seq<Range<T>>, i: int, j: int, a: T, b: T, r: Range<T>, x: T)
    requires
        obeys_cmp::<T>(),
        valid(s),
        0 <= i <= j <= s.len(),
        le(r.lo, a) && lt(a, b) && le(b, r.hi),
        in_range(r, x) <==> (in_range(Range { lo: a, hi: b }, x) || mem_between(s, i, j, x)),
    ensures
        mem(spliced(s, i, j, r), x) <==> (mem(s, x) || in_range(Range { lo: a, hi: b }, x)),
{
    reveal(mem);
    reveal(mem_between);
    let t = spliced(s, i, j, r);
    if mem(t, x) {
        let p = choose|p: int| 0 <= p < t.len() && #[trigger] in_range(t[p], x);
        lemma_spliced_index(s, i, j, r, p);
        if p < i {
            assert(in_range(s[p], x));
        } else if p == i {
            if !in_range(Range { lo: a, hi: b }, x) {
                let k = choose|k: int| i <= k < j && #[trigger] in_range(s[k], x);
                assert(in_range(s[k], x));
            }
        } else {
            assert(in_range(s[p - i - 1 + j], x));
        }
    }
    if mem(s, x) {
        let q = choose|q: int| 0 <= q < s.len() && #[trigger] in_range(s[q], x);
        if q < i {
            lemma_spliced_index(s, i, j, r, q);
            assert(in_range(t[q], x));
        } else if q < j {
            assert(i <= q < j && in_range(s[q], x));
            lemma_spliced_index(s, i, j, r, i);
            assert(in_range(t[i], x));
        } else {
            lemma_spliced_index(s, i, j, r, q - j + i + 1);
            assert(in_range(t[q - j + i + 1], x));
        }
    }
    if in_range(Range { lo: a, hi: b }, x) {
        lemma_spliced_index(s, i, j, r, i);
        assert(in_range(t[i], x));
    }
}

} // verus!
