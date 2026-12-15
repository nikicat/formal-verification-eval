//! Twelve functions as a Rust programmer would write them. Verus proves the
//! nine inside `verus!`, with only annotations added: specs, `ensures` on
//! closures, and names for intermediate iterators so that proofs can refer to
//! them. The three at the end it cannot prove as written. Lean proves four
//! of them as written (`sum_for`, `sum_range`, `half_or_zero`, `bigger`);
//! Aeneas has no model of the other eight's `std` calls.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

broadcast use {vstd::std_specs::iter::group_iter_axioms, vstd::laws_cmp::group_laws_cmp};

/// `s[0] + … + s[len - 1]`.
pub open spec fn total(s: Seq<u32>) -> int {
    s.fold_left(0, |t: int, x: u32| t + x)
}

proof fn lemma_total_bound(s: Seq<u32>)
    ensures
        0 <= total(s) <= s.len() * 0xffff_ffff,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_total_bound(s.drop_last());
    }
}

/// `u64_sum` of the widened elements is their `total`.
proof fn lemma_widen(s: Seq<u32>, w: Seq<u64>)
    requires
        w.len() == s.len(),
        forall|k: int| 0 <= k < s.len() ==> w[k] == s[k] as u64,
    ensures
        vstd::std_specs::iter::u64_sum(w) == total(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_widen(s.drop_last(), w.drop_last());
    }
}

/// Sum of the elements, widened so it cannot overflow.
pub fn sum(a: &[u32]) -> (r: u64)
    requires
        a.len() < 0x1_0000_0000,
    ensures
        r == total(a@),
{
    let m = a.iter().map(|x: &u32| -> (r: u64) ensures r == *x as u64 { *x as u64 });
    let ghost w = IteratorSpec::remaining(&m);
    let ghost p = IteratorSpec::produces(&m);
    proof {
        assert(a@.as_ref().unref() =~= a@);
        // `sum` requires every prefix it may add up to fit in a u64.
        assert forall|i: int| 0 < i <= w.len() && p.take(i).all(|b: bool| b)
            implies #[trigger] vstd::std_specs::iter::u64_sum(w.take(i)) <= u64::MAX by {
            assert forall|k: int| 0 <= k < i implies w.take(i)[k] == a@.take(i)[k] as u64 by {
                assert(p.take(i)[k]);
            }
            lemma_widen(a@.take(i), w.take(i));
            lemma_total_bound(a@.take(i));
            assert(i * 0xffff_ffff <= 0xffff_ffff_ffff_ffff) by (nonlinear_arith)
                requires i <= 0x1_0000_0000;
        }
    }
    let r = m.sum();
    proof {
        // `sum` consumes every element, so `map`'s closure ran on each.
        assert forall|k: int| 0 <= k < a@.len() implies w[k] == a@[k] as u64 by {
            assert(p[k]);
        }
        lemma_widen(a@, w);
    }
    r
}

/// Sum with a `for` loop over the slice.
pub fn sum_for(a: &[u32]) -> (r: u64)
    requires
        a.len() < 0x1_0000_0000,
    ensures
        r == total(a@),
{
    let mut s = 0u64;
    for &x in it: a
        invariant
            a.len() < 0x1_0000_0000,
            it.seq().unref() == a@,
            s == total(a@.take(it.index() as int)),
    {
        proof {
            let i = it.index() as int;
            assert(a@.take(i + 1).drop_last() =~= a@.take(i));
            lemma_total_bound(a@.take(i + 1));
            assert((i + 1) * 0xffff_ffff <= 0xffff_ffff_ffff_ffff) by (nonlinear_arith)
                requires i + 1 <= 0x1_0000_0000;
        }
        s += x as u64;
    }
    assert(a@.take(a@.len() as int) =~= a@);
    s
}

/// `0 + 1 + … + (n - 1)` with a `for` loop over a range.
pub fn sum_range(n: u32) -> (r: u64)
    ensures
        r == n * (n - 1) / 2,
{
    let mut s = 0u64;
    for i in 0..n
        invariant
            s == i * (i - 1) / 2,
    {
        assert(i * (i - 1) / 2 + i == (i + 1) * i / 2) by (nonlinear_arith);
        assert((i + 1) * i / 2 <= 0x7fff_ffff_8000_0000) by (nonlinear_arith)
            requires i < 0x1_0000_0000;
        s += i as u64;
    }
    s
}

/// Index of the first `k`, if any.
pub fn find(a: &[u32], k: u32) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < a.len() && a[i as int] == k && forall|j: int| 0 <= j < i ==> a[j] != k,
            None => forall|j: int| 0 <= j < a.len() ==> a[j] != k,
        },
{
    let r = a.iter().position(|x: &u32| -> (b: bool) ensures b == (*x == k) { *x == k });
    proof {
        assert(a@.as_ref().unref() =~= a@);
    }
    r
}

/// Every element halved, into a new `Vec`.
pub fn halves(a: &[u32]) -> (r: Vec<u32>)
    ensures
        r@ == a@.map_values(|x: u32| x / 2),
{
    let r = a.iter().map(|x: &u32| -> (r: u32) ensures r == *x / 2 { *x / 2 }).collect();
    proof {
        assert(a@.as_ref().unref() =~= a@);
    }
    r
}

/// `2·(a + b)`, or `None` on overflow.
pub fn double_sum(a: u32, b: u32) -> (r: Option<u32>)
    ensures
        r == (if 2 * (a + b) <= u32::MAX { Some((2 * (a + b)) as u32) } else { None::<u32> }),
{
    a.checked_add(b)?.checked_mul(2)
}

/// Half of the value, or 0 for `None`.
pub fn half_or_zero(x: Option<u32>) -> (r: u32)
    ensures
        r == (match x {
            Some(v) => v / 2,
            None => 0,
        }),
{
    x.map(|v: u32| -> (r: u32) ensures r == v / 2 { v / 2 }).unwrap_or(0)
}

/// Sorts pairs by their first component.
pub fn sort_by_first(v: &mut Vec<(u32, u32)>)
    ensures
        forall|i: int, j: int| 0 <= i <= j < final(v).len() ==> final(v)[i].0 <= final(v)[j].0,
        final(v)@.to_multiset() == old(v)@.to_multiset(),
{
    let key = |p: &(u32, u32)| -> (k: u32) ensures k == p.0 { p.0 };
    v.sort_by_key(key);
    proof {
        assert forall|i: int, j: int| 0 <= i < j < v.len() implies v[i].0 <= v[j].0 by {
            // vstd states "sorted by key" for the keys `key` returns.
            assert(vstd::std_specs::slice::key_le(key, v@[i], v@[j]));
            assert(call_ensures(key, (&v@[i],), v@[i].0));
            assert(call_ensures(key, (&v@[j],), v@[j].0));
        }
    }
}

pub enum Shape {
    Square(u32),
    Rect(u32, u32),
}

pub trait Area {
    spec fn spec_area(&self) -> int;

    fn area(&self) -> (r: u64)
        ensures
            r == self.spec_area(),
    ;
}

impl Area for Shape {
    open spec fn spec_area(&self) -> int {
        match self {
            Shape::Square(s) => *s * *s,
            Shape::Rect(w, h) => *w * *h,
        }
    }

    fn area(&self) -> (r: u64) {
        match self {
            Shape::Square(s) => {
                assert(*s as u64 * *s as u64 <= u64::MAX) by (nonlinear_arith) requires *s <= u32::MAX;
                *s as u64 * *s as u64
            },
            Shape::Rect(w, h) => {
                assert(*w as u64 * *h as u64 <= u64::MAX) by (nonlinear_arith)
                    requires *w <= u32::MAX, *h <= u32::MAX;
                *w as u64 * *h as u64
            },
        }
    }
}

/// Whether `a` covers more area than `b`, for any `Area`.
pub fn bigger<T: Area>(a: &T, b: &T) -> (r: bool)
    ensures
        r == (a.spec_area() > b.spec_area()),
{
    a.area() > b.area()
}

} // verus!

// Verus cannot prove these three as written; their loop versions are in
// `rewritten.rs`.

/// How many elements are below `k`. Verus accepts it, but vstd's spec of
/// `count` does not say that it runs the filter's predicate on every element,
/// so the exact count cannot be proved.
pub fn count_below(a: &[u32], k: u32) -> usize {
    a.iter().filter(|&&x| x < k).count()
}

/// The largest element, if any. Verus rejects it: vstd has no specs for
/// `copied` and `max`.
pub fn max(a: &[u32]) -> Option<u32> {
    a.iter().copied().max()
}

/// Drops every `k`. Verus rejects it: vstd has no spec for `Vec::retain`.
pub fn remove_all(v: &mut Vec<u32>, k: u32) {
    v.retain(|&x| x != k);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all() {
        let a = [3, 1, 4, 1, 5];
        assert_eq!(sum(&a), 14);
        assert_eq!(sum_for(&a), 14);
        assert_eq!(sum_range(5), 10);
        assert_eq!(count_below(&a, 4), 3);
        assert_eq!(find(&a, 1), Some(1));
        assert_eq!(find(&a, 9), None);
        assert_eq!(max(&a), Some(5));
        assert_eq!(max(&[]), None);
        assert_eq!(halves(&a), vec![1, 0, 2, 0, 2]);
        assert_eq!(double_sum(1, 2), Some(6));
        assert_eq!(double_sum(u32::MAX, 1), None);
        assert_eq!(half_or_zero(Some(9)), 4);
        assert_eq!(half_or_zero(None), 0);
        let mut v = a.to_vec();
        remove_all(&mut v, 1);
        assert_eq!(v, vec![3, 4, 5]);
        let mut p = vec![(2, 0), (1, 1), (2, 2), (0, 3)];
        sort_by_first(&mut p);
        assert_eq!(p, vec![(0, 3), (1, 1), (2, 0), (2, 2)]);
        assert!(bigger(&Shape::Square(3), &Shape::Rect(2, 4)));
    }
}
