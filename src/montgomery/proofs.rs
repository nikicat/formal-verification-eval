//! The lemmas for `montgomery.rs`.
//!
//! Z3 cannot bit-blast the whole Newton iteration (eight chained 32-bit
//! multiplications) or the 64-bit product in `reduce`: both exceed its
//! resource limit. So each Newton step is its own `bit_vector` lemma, two
//! small ones tie vstd's `wrapping_*` specs (written with `%`) to the
//! truncating casts those use, and divisibility by `2³²` is proved on
//! integers, from vstd's `div_mod` lemmas.
use super::r32;
use vstd::prelude::*;

verus! {

/// `q` is correct to 3 bits as its own inverse: `q·q ≡ 1 (mod 8)`.
pub proof fn lemma_newton_start(q: u32) by (bit_vector)
    requires
        q & 1 == 1,
    ensures
        ((q * q) as u32) & 7 == 1,
{
}

/// One Newton step doubles the correct low bits: if `q·x ≡ 1 (mod 2^k)`,
/// then `y = x·(2 - q·x)` has `q·y ≡ 1 (mod 2^2k)`. `mask` is `2^k - 1`.
pub proof fn lemma_newton_step(q: u32, x: u32, y: u32, mask: u32) by (bit_vector)
    requires
        mask == 7 || mask == 0x3f || mask == 0xfff || mask == 0xff_ffff,
        ((q * x) as u32) & mask == 1,
        y == (x * ((2 - ((q * x) as u32)) as u32)) as u32,
    ensures
        ((q * y) as u32) & ((mask * mask + 2 * mask) as u32) == 1,
{
}

/// vstd's `wrapping_mul` (`%`) is the truncation the lemmas above use.
pub proof fn lemma_wrapping_mul(a: u32, b: u32) by (bit_vector)
    ensures
        ((a as nat * b as nat) % 0x1_0000_0000 as nat) as u32 == (a * b) as u32,
{
}

/// … and so is its `wrapping_sub`.
pub proof fn lemma_wrapping_sub(a: u32, b: u32) by (bit_vector)
    ensures
        (if a - b < 0 { (a - b + 0x1_0000_0000) as u32 } else { (a - b) as u32 }) == (a - b) as u32,
{
}

/// One Newton step, as the code writes it.
pub proof fn lemma_newton(q: u32, x: u32, mask: u32)
    requires
        mask == 7 || mask == 0x3f || mask == 0xfff || mask == 0xff_ffff,
        ((q * x) as u32) & mask == 1,
    ensures
        ((q * x.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x)))) as u32)
            & ((mask * mask + 2 * mask) as u32) == 1,
{
    lemma_wrapping_mul(q, x);
    lemma_wrapping_sub(2, q.wrapping_mul(x));
    lemma_wrapping_mul(x, 2u32.wrapping_sub(q.wrapping_mul(x)));
    lemma_newton_step(q, x, x.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x))), mask);
}

/// Negating the inverse gives `-q⁻¹`.
pub proof fn lemma_negate(q: u32, x: u32) by (bit_vector)
    requires
        (q * x) as u32 == 1,
    ensures
        (q * ((0 - x) as u32)) as u32 == 0xffff_ffff,
{
}

/// Truncating a `u64` to `u32` keeps it modulo `2³²`.
pub proof fn lemma_truncate(t: u64) by (bit_vector)
    ensures
        (t as u32) as nat == (t as nat) % 0x1_0000_0000 as nat,
{
}

/// `m = (t mod 2³²)·q' mod 2³²` makes `t + m·q` a multiple of `2³²`, because
/// `q·q' ≡ -1`: `m·q ≡ t·q'·q ≡ -t (mod 2³²)`.
pub proof fn lemma_divisible(t: int, q: int, qinv: int, m: int)
    requires
        0 <= t,
        (q * qinv) % r32() == r32() - 1,
        m == ((t % r32()) * qinv) % r32(),
    ensures
        (t + m * q) % r32() == 0,
{
    use vstd::arithmetic::div_mod::*;
    use vstd::arithmetic::mul::*;
    let (r, tm) = (r32(), t % r32());
    // m·q ≡ tm·q'·q ≡ tm·(q·q' mod 2³²) = tm·(2³² - 1) ≡ -tm.
    lemma_mul_mod_noop_left(tm * qinv, q, r);
    lemma_mul_is_associative(tm, qinv, q);
    lemma_mul_is_commutative(qinv, q);
    lemma_mul_mod_noop_right(tm, q * qinv, r);
    assert(tm * (r - 1) == r * tm + (-tm)) by (nonlinear_arith);
    lemma_mod_multiples_vanish(tm, -tm, r);
    assert((m * q) % r == (-tm) % r);
    // t + m·q ≡ tm - tm = 0.
    lemma_add_mod_noop(t, m * q, r);
    lemma_mod_twice(t, r);
    lemma_add_mod_noop(tm, -tm, r);
    lemma_mod_self_0(r);
}

} // verus!
