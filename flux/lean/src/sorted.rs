//! `lower_bound` and `insert_sorted` of `../../../src/lib.rs`, transcribed.
use crate::vector::Vector;
use flux_rs::attrs::*;

defs! {
    use crate::{sorted, first_ge, inserted};
}

#[proven_externally]
#[spec(fn(a: &Vector<u32>[@v], x: u32) -> usize{r: first_ge(v.elems, v.len, x, r)} requires sorted(v.elems, v.len))]
pub fn lower_bound(a: &Vector<u32>, x: u32) -> usize {
    let mut lo: usize = 0;
    let mut hi: usize = a.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let v = a.get(mid);
        if v == x && (mid == 0 || a.get(mid - 1) < x) {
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

#[proven_externally]
#[spec(fn(v: &mut Vector<u32>[@o], x: u32) requires sorted(o.elems, o.len)
  ensures v: Vector<u32>{n: n.len == o.len + 1 && sorted(n.elems, n.len)
     && exists p { 0 <= p && p <= o.len && inserted(o.elems, n.elems, o.len, x, p) }})]
pub fn insert_sorted(v: &mut Vector<u32>, x: u32) {
    let pos = lower_bound(v, x);
    v.push(x);
    let mut i = v.len() - 1;
    while i > pos {
        v.set(i, v.get(i - 1));
        i -= 1;
    }
    v.set(pos, x);
}
