//! `src/interval_set.rs`, verified with Verus.
//!
//! This file holds the code and its contracts: what each function requires
//! and ensures, and the loop invariants. The proofs that the code meets them
//! are lemmas in `interval_set/proofs.rs`, called here in one-line `proof`
//! blocks.
//!
//! The invariants are a type invariant (`#[verifier::type_invariant]`):
//! Verus checks them wherever an `IntervalSet` is built or its field is
//! assigned, and every method may assume them on entry.
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;

pub mod order;
mod proofs;
use order::*;
use proofs::*;

verus! {

broadcast use group_order;

/// The half-open range `[lo, hi)`.
#[derive(Clone, Copy)]
pub struct Range<T> {
    pub lo: T,
    pub hi: T,
}

/// The three invariants: every range is non-empty, and each ends before the
/// next one starts (sorted, and neither overlapping nor touching).
pub open spec fn valid<T: Ord>(s: Seq<Range<T>>) -> bool {
    &&& forall|i: int| #![trigger s[i]] 0 <= i < s.len() ==> lt(s[i].lo, s[i].hi)
    &&& forall|i: int| #![trigger s[i]] 0 <= i < s.len() - 1 ==> lt(s[i].hi, s[i + 1].lo)
}

/// `x` is in one of the ranges.
#[verifier::opaque]
pub open spec fn mem<T: Ord>(s: Seq<Range<T>>, x: T) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] in_range(s[i], x)
}

/// `x` is in `[r.lo, r.hi)`.
pub open spec fn in_range<T: Ord>(r: Range<T>, x: T) -> bool {
    le(r.lo, x) && lt(x, r.hi)
}

/// Unlike in `src/`, `T: Ord` is a bound on the type itself: Verus requires
/// the type invariant to have the same bounds as the type, and the invariant
/// needs `T`'s order.
pub struct IntervalSet<T: Ord> {
    ranges: Vec<Range<T>>,
}

impl<T: Ord> IntervalSet<T> {
    /// The ranges are valid, and `T`'s comparisons are a total order.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& obeys_cmp::<T>()
        &&& valid(self.ranges@)
    }
}

impl<T: Ord + Copy> IntervalSet<T> {
    /// The ranges, as a sequence.
    pub closed spec fn view(self) -> Seq<Range<T>> {
        self.ranges@
    }

    /// Whether `x` is in the set.
    pub closed spec fn has(self, x: T) -> bool {
        mem(self.ranges@, x)
    }

    /// `T`'s comparisons must be a total order; vstd proves that for the
    /// integer types (`vstd::laws_cmp::group_laws_cmp`).
    pub fn new() -> (r: IntervalSet<T>)
        requires
            obeys_cmp::<T>(),
        ensures
            forall|x: T| !r.has(x),
    {
        reveal(mem);
        IntervalSet { ranges: Vec::new() }
    }

    /// The index of the first range with `hi >= x`, or the number of ranges.
    fn first_ending_at_or_after(&self, x: T) -> (r: usize)
        ensures
            is_first_ending(self.ranges@, x, r as int),
    {
        proof { use_type_invariant(self) }
        let mut lo: usize = 0;
        let mut hi: usize = self.ranges.len();
        while lo < hi
            invariant
                obeys_cmp::<T>(),
                valid(self.ranges@),
                lo <= hi <= self.ranges@.len(),
                forall|k: int| 0 <= k < lo ==> lt(#[trigger] self.ranges@[k].hi, x),
                forall|k: int| hi <= k < self.ranges@.len() ==> le(x, #[trigger] self.ranges@[k].hi),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            if self.ranges[mid].hi < x {
                proof { lemma_ends_before(self.ranges@, mid as int, x) }
                lo = mid + 1;
            } else {
                proof { lemma_ends_after(self.ranges@, mid as int, x) }
                hi = mid;
            }
        }
        lo
    }

    /// Whether `x` is in the set.
    pub fn contains(&self, x: T) -> (r: bool)
        ensures
            r == self.has(x),
    {
        proof { use_type_invariant(self) }
        let i = self.first_ending_at_or_after(x);
        proof { lemma_only_candidate(self.ranges@, i as int, x) }
        i < self.ranges.len() && self.ranges[i].lo <= x && x < self.ranges[i].hi
    }

    /// Merges `[a, b)` with the ranges from `i` on that overlap or touch it.
    /// Returns the merged range `[lo, hi)` and the first range `j` after it.
    fn merge_from(&self, i: usize, a: T, b: T) -> (r: (T, T, usize))
        requires
            obeys_cmp::<T>(),
            valid(self.ranges@),
            lt(a, b),
            is_first_ending(self.ranges@, a, i as int),
        ensures
            ({
                let (lo, hi, j) = r;
                let s = self.ranges@;
                &&& i <= j <= s.len()
                &&& le(lo, a) && lt(a, b) && le(b, hi)
                &&& i > 0 ==> lt(s[i - 1].hi, lo)
                &&& j < s.len() ==> lt(hi, s[j as int].lo)
                &&& covers(s, i as int, j as int, a, b, lo, hi)
            }),
    {
        let mut lo = a;
        let mut hi = b;
        let mut j = i;
        proof { lemma_merge_start(self.ranges@, i as int, a, b) }
        while j < self.ranges.len() && self.ranges[j].lo <= b
            invariant
                merge_inv(self.ranges@, i as int, j as int, a, b, lo, hi),
            decreases self.ranges@.len() - j,
        {
            let r = self.ranges[j];
            proof { lemma_merge_step(self.ranges@, i as int, j as int, a, b, lo, hi) }
            if r.lo < lo {
                lo = r.lo;
            }
            if r.hi > hi {
                hi = r.hi;
            }
            j += 1;
        }
        proof { lemma_merge_end(self.ranges@, i as int, j as int, a, b, lo, hi) }
        (lo, hi, j)
    }

    /// The new ranges: `s[..i]`, then `[lo, hi)`, then `s[j..]`.
    fn splice(v: &Vec<Range<T>>, i: usize, r: Range<T>, j: usize) -> (out: Vec<Range<T>>)
        requires
            i <= j <= v@.len(),
            v@.len() < usize::MAX,
        ensures
            out@ == spliced(v@, i as int, j as int, r),
    {
        let mut out: Vec<Range<T>> = Vec::new();
        let mut k: usize = 0;
        while k < i
            invariant
                i <= j <= v@.len(),
                k <= i,
                out@ == v@.subrange(0, k as int),
            decreases i - k,
        {
            out.push(v[k]);
            k += 1;
        }
        out.push(r);
        let ghost mid = out@;
        let mut k: usize = j;
        while k < v.len()
            invariant
                j <= k <= v@.len(),
                out@ == mid + v@.subrange(j as int, k as int),
            decreases v@.len() - k,
        {
            out.push(v[k]);
            k += 1;
        }
        out
    }

    /// Adds every value of `[a, b)` to the set.
    pub fn insert_range(&mut self, a: T, b: T)
        requires
            old(self).view().len() < usize::MAX,
        ensures
            forall|x: T| #[trigger] final(self).has(x) <==> (old(self).has(x) || in_range(Range { lo: a, hi: b }, x)),
    {
        proof { use_type_invariant(&*self) }
        if a >= b {
            proof { lemma_empty_range(a, b) }
            return;
        }
        let i = self.first_ending_at_or_after(a);
        let (lo, hi, j) = self.merge_from(i, a, b);
        let r = Range { lo, hi };
        let out = Self::splice(&self.ranges, i, r, j);
        proof { lemma_splice(self.ranges@, i as int, j as int, a, b, r) }
        self.ranges = out;
    }
}

} // verus!
