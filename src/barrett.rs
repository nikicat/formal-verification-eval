//! Barrett reduction: `x mod q` without a division at run time.
//!
//! The modulus `q` is fixed when the reducer is built, which computes
//! `m = ⌊2³² / q⌋` once (one division). After that, `reduce(x)` estimates
//! the quotient as `⌊x·m / 2³²⌋` (a multiply and a shift), subtracts that
//! many `q`s, and corrects the estimate with at most one more subtraction.
//! This is how cryptographic code (ML-KEM, ML-DSA) reduces modulo its prime.
//!
//! # Verification
//!
//! Like `interval_set.rs`, this file is both the shipped code and its Verus
//! proof; `lean/Playground/Barrett.lean` proves the same code with Aeneas.
//! The fact both proofs need: the estimate is never too big, and at most one
//! too small, so `x - quot·q` is in `[0, 2q)`.

use vstd::prelude::*;

verus! {

/// `2³²`.
pub open spec fn two32() -> int {
    0x1_0000_0000
}

/// Reduces `u32` values modulo a fixed `q > 1`.
pub struct Barrett {
    q: u32,
    m: u64,
}

/// The Barrett bound: with `m = ⌊2³²/q⌋` and `quot = ⌊x·m / 2³²⌋`, the
/// product `x·m` fits in 64 bits, and `x - quot·q` is in `[0, 2q)`.
proof fn lemma_barrett(x: int, q: int, m: int)
    requires
        0 <= x < two32(),
        1 < q < two32(),
        m == two32() / q,
    ensures
        0 <= x * m < two32() * two32(),
        0 <= x - (x * m / two32()) * q < 2 * q,
{
    let t = two32();
    // m·q ≤ 2³² < (m + 1)·q.
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t, q);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(t, q);
    assert(m * q <= t < m * q + q) by (nonlinear_arith)
        requires t == q * m + t % q, 0 <= t % q < q;
    assert(0 <= m <= t) by (nonlinear_arith) requires m * q <= t, 1 < q, t == two32(),
        m == t / q;
    assert(0 <= x * m < t * t) by (nonlinear_arith) requires 0 <= x < t, 0 <= m <= t, 1 < q,
        m * q <= t;
    // x·m = quot·2³² + rest, 0 ≤ rest < 2³².
    let quot = x * m / t;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x * m, t);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(x * m, t);
    // Never too big: quot·2³²·q ≤ x·m·q ≤ x·2³².
    assert(quot * q <= x) by (nonlinear_arith)
        requires x * m == t * quot + (x * m) % t, 0 <= (x * m) % t, m * q <= t, 0 <= x,
            0 < q, 0 < t;
    // At most one too small: x·2³² - x·q < x·m·q < (quot + 1)·2³²·q, and x < 2³².
    assert(x < (quot + 2) * q) by (nonlinear_arith)
        requires x * m == t * quot + (x * m) % t, (x * m) % t < t, t < m * q + q, 0 <= x < t,
            0 < q;
    assert(x - quot * q < 2 * q) by (nonlinear_arith) requires x < (quot + 2) * q;
}

impl Barrett {
    /// `m = ⌊2³² / q⌋`.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& 1 < self.q
        &&& self.m == two32() / self.q as int
    }

    /// The modulus.
    pub closed spec fn modulus(self) -> int {
        self.q as int
    }

    /// A reducer modulo `q`.
    pub fn new(q: u32) -> (r: Barrett)
        requires
            1 < q,
        ensures
            r.modulus() == q,
    {
        Barrett { q, m: 0x1_0000_0000u64 / q as u64 }
    }

    /// `x mod q`.
    pub fn reduce(&self, x: u32) -> (r: u32)
        ensures
            r == x as int % self.modulus(),
    {
        proof {
            use_type_invariant(self);
            lemma_barrett(x as int, self.q as int, self.m as int);
        }
        let xm = x as u64 * self.m;
        assert(xm >> 32 == xm / 0x1_0000_0000) by (bit_vector);
        let quot = (xm >> 32) as u32;
        let r = x - quot * self.q;
        proof {
            let (xi, qi) = (x as int, self.q as int);
            if r >= self.q {
                assert(xi == (quot + 1) * qi + (r - qi)) by (nonlinear_arith)
                    requires r == xi - quot * qi;
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(xi, qi, quot + 1, r - qi);
            } else {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(xi, qi, quot as int, r as int);
            }
        }
        if r >= self.q { r - self.q } else { r }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_rem() {
        let mut seed: u32 = 12345;
        let mut next = || {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            seed
        };
        let qs = [2, 3, 7, 3329, 8_380_417, 65_537, u32::MAX / 2 + 1, u32::MAX - 1, u32::MAX];
        for q in qs {
            let b = Barrett::new(q);
            for x in [0, 1, q - 1, q, u32::MAX - 1, u32::MAX] {
                assert_eq!(b.reduce(x), x % q, "x = {x}, q = {q}");
            }
            for _ in 0..10_000 {
                let x = next();
                assert_eq!(b.reduce(x), x % q, "x = {x}, q = {q}");
            }
        }
    }
}
