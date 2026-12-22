//! BUG: `hi` starts at `len - 1`, as in `../../../demo/src/lib.rs`; otherwise
//! `../../src/lower_bound.rs`.
use crate::trusted::Slice;
use flux_rs::attrs::*;

defs! {
    use crate::trusted::{Arr, at, sorted};

    qualifier Before(lo: int, x: int, k: int, a: Arr) { (0 <= k && k < lo) => at(a, k) < x }
    qualifier From(hi: int, x: int, k: int, a: Arr, n: int) { (hi <= k && k < n) => x <= at(a, k) }
}

#[spec(fn(a: &Slice[@s], x: u32, k: usize)
       -> usize{r: r <= s.len && (k < r => at(s.elems, k) < x)
                   && ((r <= k && k < s.len) => x <= at(s.elems, k))}
       requires sorted(s.elems, s.len))]
pub fn lower_bound(a: &Slice, x: u32, _k: usize) -> usize {
    let mut lo: usize = 0;
    let mut hi: usize = a.len() - 1;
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
