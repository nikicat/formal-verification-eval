//! Planted bugs, under the specs of the correct functions. A proof that
//! stops working says little, so these are `#[should_fail]`: Flux then
//! exports the negation of what it would have to prove, and the Lean proofs
//! show that no loop invariant can make these functions meet their specs.
use crate::interval_set::Range;
use crate::sorted::lower_bound;
use crate::vector::Vector;
use flux_rs::attrs::*;

defs! {
    use crate::{sorted, first_ge, inserted, valid, first_ending, merged};
}

/// PR #1: returns any copy of `x`, not the first.
#[proven_externally]
#[should_fail]
#[spec(fn(a: &Vector<u32>[@v], x: u32) -> usize{r: first_ge(v.elems, v.len, x, r)} requires sorted(v.elems, v.len))]
pub fn lower_bound_any_copy(a: &Vector<u32>, x: u32) -> usize {
    let mut lo: usize = 0;
    let mut hi: usize = a.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let v = a.get(mid);
        if v == x {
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

/// The shift stops one short, so `x` overwrites an element.
#[proven_externally]
#[should_fail]
#[spec(fn(v: &mut Vector<u32>[@o], x: u32) requires sorted(o.elems, o.len)
  ensures v: Vector<u32>{n: n.len == o.len + 1 && sorted(n.elems, n.len)
     && exists p { 0 <= p && p <= o.len && inserted(o.elems, n.elems, o.len, x, p) }})]
pub fn insert_sorted_overwrites(v: &mut Vector<u32>, x: u32) {
    let pos = lower_bound(v, x);
    v.push(x);
    let mut i = v.len() - 1;
    while i - pos > 1 {
        v.set(i, v.get(i - 1));
        i -= 1;
    }
    v.set(pos, x);
}

/// `<` for `<=`: a range that starts exactly at `b` is not merged, and then
/// touches the new one.
#[proven_externally]
#[should_fail]
#[spec(fn(&Vector<Range>[@s], i: usize, a: u32, b: u32) -> (u32[#l], u32[#h], usize[#j])
    requires valid(s.elems, s.len) && a < b && first_ending(s.elems, s.len, a, i)
    ensures merged(s.elems, s.len, i, a, b, l, h, j))]
pub fn merge_not_touching(ranges: &Vector<Range>, i: usize, a: u32, b: u32) -> (u32, u32, usize) {
    let mut lo = a;
    let mut hi = b;
    let mut j = i;
    while j < ranges.len() && ranges.get(j).lo < b {
        let r = ranges.get(j);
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
