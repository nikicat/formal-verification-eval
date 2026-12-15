//! A set of values of any totally ordered type `T` (integers, for
//! example), stored as ranges.
//!
//! The ranges are half-open (`[lo, hi)`), and the set keeps three
//! invariants, which together make the representation of every set unique:
//!
//! 1. every range is non-empty: `lo < hi`;
//! 2. the ranges are sorted;
//! 3. they neither overlap nor touch: `ranges[i].hi < ranges[i + 1].lo`.
//!
//! Only comparisons are used on `T`, never arithmetic. Because ranges are
//! half-open, the largest value of `T` (`u32::MAX`, say) can never be in
//! the set.
//!
//! # Verification
//!
//! This one file is the code that `cargo` builds, that Verus verifies, and
//! that Aeneas translates to Lean (`lean/Playground/IntervalSet.lean`
//! proves it there too). Everything inside `verus! { ... }` that is not
//! executable code (specs, contracts, loop invariants, `proof` blocks,
//! `ghost` variables) is erased by the macro in a normal build, so `cargo`
//! and Aeneas see plain Rust. Imports used only by specs and proofs are
//! behind `#[cfg(verus_keep_ghost)]`, which only Verus sets, and so are
//! the modules `order` and `proofs`, which hold nothing else.
//!
//! This file holds the code and its contracts: what each function requires
//! and ensures, and the loop invariants. The proofs that the code meets them
//! are lemmas in `interval_set/proofs.rs`, called here in one-line `proof`
//! blocks.
//!
//! The invariants are a type invariant (`#[verifier::type_invariant]`):
//! Verus checks them wherever an `IntervalSet` is built or its field is
//! assigned, and every method may assume them on entry.

use vstd::prelude::*;

// Specs and proofs only: compiled by Verus, not by cargo.
#[cfg(verus_keep_ghost)]
use vstd::laws_cmp::obeys_cmp;
#[cfg(verus_keep_ghost)]
pub mod order;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
use order::*;
#[cfg(verus_keep_ghost)]
use proofs::*;

verus! {

broadcast use group_order;

/// The half-open range `[lo, hi)`.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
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

    /// The ranges, in order.
    pub fn ranges(&self) -> (r: &[Range<T>])
        ensures
            r@ == self@,
    {
        &self.ranges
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

/// Plain Rust, outside `verus!`: `Default` cannot carry the `obeys_cmp`
/// precondition of `new`, so Verus does not check this.
impl<T: Ord + Copy> Default for IntervalSet<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn insert_and_contains() {
        let mut s = IntervalSet::new();
        s.insert_range(10, 20);
        s.insert_range(30, 40);
        assert!(s.contains(10) && s.contains(19) && !s.contains(20) && !s.contains(9));
        assert!(!s.contains(25) && s.contains(30));
        // Overlapping both: one range.
        s.insert_range(15, 35);
        assert_eq!(s.ranges(), &[Range { lo: 10, hi: 40 }]);
        // Touching: merged, not kept side by side.
        s.insert_range(40, 45);
        s.insert_range(5, 10);
        assert_eq!(s.ranges(), &[Range { lo: 5, hi: 45 }]);
        // Empty ranges are ignored.
        s.insert_range(50, 50);
        s.insert_range(60, 55);
        assert_eq!(s.ranges(), &[Range { lo: 5, hi: 45 }]);
        // At the top of the u32 range.
        s.insert_range(u32::MAX - 1, u32::MAX);
        assert!(s.contains(u32::MAX - 1) && !s.contains(u32::MAX));
    }

    /// Against a plain bitmap, on random inserts in a small universe.
    #[test]
    fn matches_bitmap() {
        let mut seed: u32 = 12345;
        let mut next = |m: u32| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            (seed >> 16) % m
        };
        for _ in 0..200 {
            let mut s = IntervalSet::new();
            let mut bits = [false; 64];
            for _ in 0..12 {
                let a = next(64);
                let b = next(64);
                s.insert_range(a, b);
                for x in a..b {
                    bits[x as usize] = true;
                }
                for x in 0..64u32 {
                    assert_eq!(s.contains(x), bits[x as usize], "x = {x}");
                }
                let r = s.ranges();
                for w in r.windows(2) {
                    assert!(w[0].hi < w[1].lo, "{r:?}");
                }
                assert!(r.iter().all(|r| r.lo < r.hi), "{r:?}");
            }
        }
    }
}
