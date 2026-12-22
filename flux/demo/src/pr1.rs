//! BUG: returns on any exact match, not the first (PR #1); otherwise
//! `../../src/lower_bound.rs`.
use crate::trusted::Slice;
use flux_rs::attrs::*;

defs! {
    use crate::trusted::{Arr, at, sorted};

}

#[spec(fn(a: &Slice[@s], x: u32, k: usize)
       -> usize{r: r <= s.len && (k < r => at(s.elems, k) < x)
                   && ((r <= k && k < s.len) => x <= at(s.elems, k))}
       requires sorted(s.elems, s.len))]
pub fn lower_bound(a: &Slice, x: u32, _k: usize) -> usize {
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
