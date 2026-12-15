//! Loop versions of the functions of `as_written.rs` that a tool could not
//! verify as written. The first three are for both tools; the last three
//! only for Lean, since Verus proves the originals.

use vstd::prelude::*;

verus! {

/// How many elements are below `k`.
pub fn count_below(a: &[u32], k: u32) -> (r: usize)
    ensures
        r == a@.filter(|x: u32| x < k).len(),
{
    let mut n: usize = 0;
    for &x in it: a
        invariant
            it.seq().unref() == a@,
            n == a@.take(it.index() as int).filter(|x: u32| x < k).len(),
            n <= it.index(),
    {
        proof {
            let i = it.index() as int;
            assert(a@.take(i + 1).drop_last() =~= a@.take(i));
            reveal_with_fuel(Seq::filter, 1);
        }
        if x < k {
            n += 1;
        }
    }
    assert(a@.take(a@.len() as int) =~= a@);
    n
}

/// The largest element, if any.
pub fn max(a: &[u32]) -> (r: Option<u32>)
    ensures
        match r {
            Some(m) => a@.contains(m) && forall|j: int| 0 <= j < a.len() ==> a[j] <= m,
            None => a.len() == 0,
        },
{
    let mut best: Option<u32> = None;
    for &x in it: a
        invariant
            it.seq().unref() == a@,
            match best {
                Some(m) => a@.take(it.index() as int).contains(m)
                    && forall|j: int| 0 <= j < it.index() ==> a[j] <= m,
                None => it.index() == 0,
            },
    {
        let ghost i = it.index() as int;
        proof {
            assert(a@.take(i + 1) =~= a@.take(i).push(a@[i]));
            assert(x == a@[i]);
        }
        best = match best {
            Some(m) if m >= x => Some(m),
            _ => Some(x),
        };
        proof {
            let m = best.unwrap();
            if m == x {
                assert(a@.take(i + 1)[i] == m);
            } else {
                let j = choose|j: int| 0 <= j < i && a@.take(i)[j] == m;
                assert(a@.take(i + 1)[j] == m);
            }
        }
    }
    assert(a@.take(a@.len() as int) =~= a@);
    best
}

/// Drops every `k`.
pub fn remove_all(v: &mut Vec<u32>, k: u32)
    ensures
        final(v)@ == old(v)@.filter(|x: u32| x != k),
{
    let mut kept = Vec::new();
    for &x in it: v.iter()
        invariant
            it.seq().unref() == v@,
            kept@ == v@.take(it.index() as int).filter(|x: u32| x != k),
    {
        proof {
            let i = it.index() as int;
            assert(v@.take(i + 1).drop_last() =~= v@.take(i));
            reveal_with_fuel(Seq::filter, 1);
        }
        if x != k {
            kept.push(x);
        }
    }
    assert(v@.take(v@.len() as int) =~= v@);
    *v = kept;
}

} // verus!

// For Lean only: Verus proves the originals in `as_written.rs`.

/// Index of the first `k`, if any.
pub fn find(a: &[u32], k: u32) -> Option<usize> {
    for i in 0..a.len() {
        if a[i] == k {
            return Some(i);
        }
    }
    None
}

/// Every element halved, into a new `Vec`.
pub fn halves(a: &[u32]) -> Vec<u32> {
    let mut r = Vec::new();
    for &x in a {
        r.push(x / 2);
    }
    r
}

/// `2·(a + b)`, or `None` on overflow.
pub fn double_sum(a: u32, b: u32) -> Option<u32> {
    match a.checked_add(b) {
        Some(s) => s.checked_mul(2),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_as_written() {
        use crate::as_written as w;
        let a = [3, 1, 4, 1, 5];
        for k in 0..7 {
            assert_eq!(count_below(&a, k), w::count_below(&a, k));
            assert_eq!(find(&a, k), w::find(&a, k));
            let (mut v1, mut v2) = (a.to_vec(), a.to_vec());
            remove_all(&mut v1, k);
            w::remove_all(&mut v2, k);
            assert_eq!(v1, v2);
        }
        assert_eq!(max(&a), w::max(&a));
        assert_eq!(max(&[]), w::max(&[]));
        assert_eq!(halves(&a), w::halves(&a));
        for (x, y) in [(1, 2), (u32::MAX, 1), (1 << 30, 1 << 30), (1 << 30, 0)] {
            assert_eq!(double_sum(x, y), w::double_sum(x, y));
        }
    }
}
