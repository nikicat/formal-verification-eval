//! `T`'s order, as the contracts of `interval_set.rs` use it: `lt` and `le`
//! are what the code's comparisons return when `T`'s order is lawful
//! (`obeys_cmp::<T>()`, which vstd proves for the integer types), and the
//! laws of a total order, proved from that.
use core::cmp::Ordering;
use vstd::laws_cmp::{
    obeys_cmp, obeys_cmp_ord, obeys_cmp_partial_ord, obeys_partial_cmp_spec_properties,
};
use vstd::laws_eq::obeys_eq_spec_properties;
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec};

verus! {

/// `a < b` in `T`'s order: what `a < b` returns in the code, when the order
/// is lawful (`obeys_cmp::<T>()`).
#[verifier::opaque]
pub open spec fn lt<T: Ord>(a: T, b: T) -> bool {
    a.partial_cmp_spec(&b) == Some(Ordering::Less)
}

/// `a <= b`.
pub open spec fn le<T: Ord>(a: T, b: T) -> bool {
    !lt(b, a)
}

/// What the code's `<`, `>`, `<=` and `>=` return, in terms of `lt`.
pub broadcast proof fn lemma_cmp_lt<T: Ord>(a: T, b: T)
    requires
        obeys_cmp::<T>(),
    ensures
        T::obeys_partial_cmp_spec(),
        #[trigger] a.partial_cmp_spec(&b) == Some(Ordering::Less) <==> lt(a, b),
        a.partial_cmp_spec(&b) == Some(Ordering::Greater) <==> lt(b, a),
        (a.partial_cmp_spec(&b) matches Some(Ordering::Less | Ordering::Equal)) <==> !lt(b, a),
        (a.partial_cmp_spec(&b) matches Some(Ordering::Greater | Ordering::Equal)) <==> !lt(a, b),
{
    reveal(lt);
    reveal(obeys_cmp_ord);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_eq_spec_properties);
    assert(a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)));
    assert(b.partial_cmp_spec(&a) == Some(b.cmp_spec(&a)));
}

pub broadcast proof fn lemma_lt_irrefl<T: Ord>(a: T)
    requires
        obeys_cmp::<T>(),
    ensures
        !#[trigger] lt(a, a),
{
    reveal(lt);
    reveal(obeys_cmp_ord);
    reveal(obeys_partial_cmp_spec_properties);
    assert(a.partial_cmp_spec(&a) == Some(a.cmp_spec(&a)));
}

pub broadcast proof fn lemma_lt_trans<T: Ord>(a: T, b: T, c: T)
    requires
        obeys_cmp::<T>(),
        #[trigger] lt(a, b),
        #[trigger] lt(b, c),
    ensures
        lt(a, c),
{
    reveal(lt);
    reveal(obeys_partial_cmp_spec_properties);
}

/// `a < b` and `b <= c` give `a < c`.
pub broadcast proof fn lemma_lt_le_trans<T: Ord>(a: T, b: T, c: T)
    requires
        obeys_cmp::<T>(),
        #[trigger] lt(a, b),
        !#[trigger] lt(c, b),
    ensures
        lt(a, c),
{
    reveal(lt);
    reveal(obeys_cmp_ord);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_eq_spec_properties);
    assert(c.partial_cmp_spec(&b) == Some(c.cmp_spec(&b)));
    assert(a.partial_cmp_spec(&c) == Some(a.cmp_spec(&c)));
    assert(b.partial_cmp_spec(&c) == Some(b.cmp_spec(&c)));
    assert(a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)));
    if c.cmp_spec(&b) == Ordering::Equal {
        // c ~ b, so a vs c is a vs b.
        assert(c.eq_spec(&b));
        if a.cmp_spec(&c) == Ordering::Equal {
            assert(a.eq_spec(&c));
            assert(a.eq_spec(&b));
        }
        if a.cmp_spec(&c) == Ordering::Greater {
            assert(c.partial_cmp_spec(&a) == Some(Ordering::Less));
        }
    } else {
        assert(b.partial_cmp_spec(&c) == Some(Ordering::Less));
    }
}

/// `a <= b` and `b < c` give `a < c`.
pub broadcast proof fn lemma_le_lt_trans<T: Ord>(a: T, b: T, c: T)
    requires
        obeys_cmp::<T>(),
        !#[trigger] lt(b, a),
        #[trigger] lt(b, c),
    ensures
        lt(a, c),
{
    reveal(lt);
    reveal(obeys_cmp_ord);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_eq_spec_properties);
    assert(b.partial_cmp_spec(&a) == Some(b.cmp_spec(&a)));
    assert(a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)));
    assert(a.partial_cmp_spec(&c) == Some(a.cmp_spec(&c)));
    assert(c.partial_cmp_spec(&a) == Some(c.cmp_spec(&a)));
    if b.cmp_spec(&a) == Ordering::Equal {
        assert(b.eq_spec(&a));
        assert(a.eq_spec(&b));
        if a.cmp_spec(&c) == Ordering::Equal {
            assert(a.eq_spec(&c));
            assert(b.eq_spec(&c));
        }
        if a.cmp_spec(&c) == Ordering::Greater {
            assert(c.partial_cmp_spec(&a) == Some(Ordering::Less));
        }
    } else {
        assert(a.partial_cmp_spec(&b) == Some(Ordering::Less));
    }
}

pub broadcast group group_order {
    lemma_cmp_lt,
    lemma_lt_irrefl,
    lemma_lt_trans,
    lemma_lt_le_trans,
    lemma_le_lt_trans,
}

/// The integer types' order is lawful, so `IntervalSet::<u32>::new()` can be
/// called.
proof fn lemma_u32_lawful()
    ensures
        obeys_cmp::<u32>(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
}

} // verus!
