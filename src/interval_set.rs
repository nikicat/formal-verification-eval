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
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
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
        while j < self.ranges.len() && self.ranges[j].lo <= b {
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
