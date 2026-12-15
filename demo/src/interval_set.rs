//! The pre-verification version of `../../src/interval_set.rs`.
//!
//! BUG (invariant): the merge loop in `insert_range` only merges ranges
//! that overlap `[a, b)`, not a range that starts right where it ends
//! (`lo == b`). Inserting `[5, 10)` then `[0, 5)` keeps `[0, 5)` and
//! `[5, 10)` side by side, which breaks invariant 3. `contains` relies on
//! it: its binary search stops at `[0, 5)`, so `contains(5)` is false.
//! The hand-written test below misses it; the random test against a bitmap
//! in `../../src/interval_set.rs` finds it.
//!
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

/// The half-open range `[lo, hi)`.
#[derive(Clone, Copy)]
pub struct Range<T> {
    pub lo: T,
    pub hi: T,
}

pub struct IntervalSet<T> {
    ranges: Vec<Range<T>>,
}

impl<T: Ord + Copy> IntervalSet<T> {
    pub fn new() -> IntervalSet<T> {
        IntervalSet { ranges: Vec::new() }
    }

    /// The ranges, in order.
    pub fn ranges(&self) -> &[Range<T>] {
        &self.ranges
    }

    /// The index of the first range with `hi >= x`, or the number of ranges.
    /// Every range before it ends before `x`.
    fn first_ending_at_or_after(&self, x: T) -> usize {
        let mut lo = 0;
        let mut hi = self.ranges.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.ranges[mid].hi < x {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// Whether `x` is in the set.
    pub fn contains(&self, x: T) -> bool {
        let i = self.first_ending_at_or_after(x);
        // Ranges before i end before x; ranges after i start after
        // ranges[i].hi >= x. Only ranges[i] can contain x.
        i < self.ranges.len() && self.ranges[i].lo <= x && x < self.ranges[i].hi
    }

    /// Adds every value of `[a, b)` to the set.
    pub fn insert_range(&mut self, a: T, b: T) {
        if a >= b {
            return;
        }
        // Ranges before i end before a, and do not touch [a, b).
        let i = self.first_ending_at_or_after(a);
        // Ranges i..j overlap or touch [a, b): merge them into [lo, hi).
        let mut lo = a;
        let mut hi = b;
        let mut j = i;
        while j < self.ranges.len() && self.ranges[j].lo < b { // BUG: should be `<= b`
            if self.ranges[j].lo < lo {
                lo = self.ranges[j].lo;
            }
            if self.ranges[j].hi > hi {
                hi = self.ranges[j].hi;
            }
            j += 1;
        }
        // Rebuild: the ranges before i, the merged range, the ranges from j.
        let mut out = Vec::new();
        let mut k = 0;
        while k < i {
            out.push(self.ranges[k]);
            k += 1;
        }
        out.push(Range { lo, hi });
        let mut k = j;
        while k < self.ranges.len() {
            out.push(self.ranges[k]);
            k += 1;
        }
        self.ranges = out;
    }
}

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
        s.insert_range(15, 35);
        s.insert_range(40, 45);
        s.insert_range(5, 10);
        assert!(s.contains(5) && s.contains(44) && !s.contains(45) && !s.contains(4));
    }
}
