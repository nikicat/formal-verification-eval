//! `../../../src/interval_set.rs`, transcribed for `u32`: the shipped one is
//! generic. The specs of `insert_range`, `remove_range` and `contains` are
//! about the set of values, and say that the ranges stay valid.
use crate::vector::Vector;
use flux_rs::attrs::*;

defs! {
    use crate::{Arr, valid, mem, first_ending, merged, spliced, first_starting, trimmed};
}

#[derive(Clone, Copy)]
#[refined_by(lo: int, hi: int)]
pub struct Range {
    #[field(u32[lo])]
    pub lo: u32,
    #[field(u32[hi])]
    pub hi: u32,
}

#[refined_by(elems: Arr<Range>, len: int)]
pub struct IntervalSet {
    #[field(Vector<Range>[{elems: elems, len: len}])]
    ranges: Vector<Range>,
}

impl IntervalSet {
    #[proven_externally]
    #[spec(fn() -> IntervalSet{s: valid(s.elems, s.len) && forall x { !mem(s.elems, s.len, x) }})]
    pub fn new() -> IntervalSet {
        IntervalSet {
            ranges: Vector::new(),
        }
    }

    #[proven_externally]
    #[spec(fn(&IntervalSet[@s], x: u32) -> usize{r: first_ending(s.elems, s.len, x, r)} requires valid(s.elems, s.len))]
    fn first_ending_at_or_after(&self, x: u32) -> usize {
        let mut lo: usize = 0;
        let mut hi: usize = self.ranges.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.ranges.get(mid).hi < x {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    #[proven_externally]
    #[spec(fn(&IntervalSet[@s], x: u32) -> bool[mem(s.elems, s.len, x)] requires valid(s.elems, s.len))]
    pub fn contains(&self, x: u32) -> bool {
        let i = self.first_ending_at_or_after(x);
        i < self.ranges.len() && self.ranges.get(i).lo <= x && x < self.ranges.get(i).hi
    }

    #[proven_externally]
    #[spec(fn(&IntervalSet[@s], i: usize, a: u32, b: u32) -> (u32[#l], u32[#h], usize[#j])
        requires valid(s.elems, s.len) && a < b && first_ending(s.elems, s.len, a, i)
        ensures merged(s.elems, s.len, i, a, b, l, h, j))]
    fn merge_from(&self, i: usize, a: u32, b: u32) -> (u32, u32, usize) {
        let mut lo = a;
        let mut hi = b;
        let mut j = i;
        while j < self.ranges.len() && self.ranges.get(j).lo <= b {
            let r = self.ranges.get(j);
            if r.lo < lo {
                lo = r.lo;
            }
            if r.hi > hi {
                hi = r.hi;
            }
            j += 1;
        }
        (lo, hi, j)
    }

    #[proven_externally]
    #[spec(fn(v: &Vector<Range>[@s], i: usize, mid: &Vector<Range>[@m], j: usize) -> Vector<Range>{o: spliced(s.elems, s.len, i, m.elems, m.len, j, o.elems, o.len)}
        requires i <= j && j <= s.len)]
    fn splice(v: &Vector<Range>, i: usize, mid: &Vector<Range>, j: usize) -> Vector<Range> {
        let mut out: Vector<Range> = Vector::new();
        let mut k: usize = 0;
        while k < i {
            out.push(v.get(k));
            k += 1;
        }
        let mut k: usize = 0;
        while k < mid.len() {
            out.push(mid.get(k));
            k += 1;
        }
        let mut k: usize = j;
        while k < v.len() {
            out.push(v.get(k));
            k += 1;
        }
        out
    }

    #[proven_externally]
    #[spec(fn(self: &mut IntervalSet[@s], a: u32, b: u32)
        requires valid(s.elems, s.len)
        ensures self: IntervalSet{t: valid(t.elems, t.len)
            && forall x { mem(t.elems, t.len, x) == (mem(s.elems, s.len, x) || (a <= x && x < b)) }})]
    pub fn insert_range(&mut self, a: u32, b: u32) {
        if a >= b {
            return;
        }
        let i = self.first_ending_at_or_after(a);
        let (lo, hi, j) = self.merge_from(i, a, b);
        let mut mid = Vector::new();
        mid.push(Range { lo, hi });
        self.ranges = Self::splice(&self.ranges, i, &mid, j);
    }

    #[proven_externally]
    #[spec(fn(&IntervalSet[@s], i: usize, b: u32) -> usize{j: first_starting(s.elems, s.len, i, b, j)} requires i <= s.len)]
    fn first_starting_from(&self, i: usize, b: u32) -> usize {
        let mut j = i;
        while j < self.ranges.len() && self.ranges.get(j).lo < b {
            j += 1;
        }
        j
    }

    #[proven_externally]
    #[spec(fn(&IntervalSet[@s], i: usize, j: usize, a: u32, b: u32) -> Vector<Range>{m: trimmed(s.elems, i, j, a, b, m.elems, m.len)}
        requires i <= j && j <= s.len)]
    fn trim(&self, i: usize, j: usize, a: u32, b: u32) -> Vector<Range> {
        let mut mid: Vector<Range> = Vector::new();
        if i < j {
            let first = self.ranges.get(i);
            if first.lo < a {
                mid.push(Range {
                    lo: first.lo,
                    hi: a,
                });
            }
            let last = self.ranges.get(j - 1);
            if b < last.hi {
                mid.push(Range { lo: b, hi: last.hi });
            }
        }
        mid
    }

    #[proven_externally]
    #[spec(fn(self: &mut IntervalSet[@s], a: u32, b: u32)
        requires valid(s.elems, s.len)
        ensures self: IntervalSet{t: valid(t.elems, t.len)
            && forall x { mem(t.elems, t.len, x) == (mem(s.elems, s.len, x) && !(a <= x && x < b)) }})]
    pub fn remove_range(&mut self, a: u32, b: u32) {
        if a >= b {
            return;
        }
        let i = self.first_ending_at_or_after(a);
        let j = self.first_starting_from(i, b);
        let mid = self.trim(i, j, a, b);
        self.ranges = Self::splice(&self.ranges, i, &mid, j);
    }
}

#[cfg(test)]
impl IntervalSet {
    pub fn to_pairs(&self) -> Vec<(u32, u32)> {
        self.ranges
            .as_slice()
            .iter()
            .map(|r| (r.lo, r.hi))
            .collect()
    }
}
