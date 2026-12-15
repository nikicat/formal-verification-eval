//! Montgomery reduction: `t·R⁻¹ mod q` with `R = 2³²`, without a division.
//!
//! For an odd modulus `q`, `new(q)` computes `q' = -q⁻¹ mod 2³²` once, by
//! Newton's iteration on wrapping `u32` arithmetic: each step doubles the
//! number of correct low bits, and `q` itself is already correct to 3. Then
//! `reduce(t)`, for `t < q·2³²`, picks `m = t·q' mod 2³²` so that `t + m·q`
//! is a multiple of `2³²`, shifts it down, and subtracts `q` at most once.
//! The result is `t·R⁻¹ mod q`: cryptographic code (ML-DSA, for example)
//! keeps numbers multiplied by `R` and multiplies them with this.
//!
//! # Verification
//!
//! Like `barrett.rs`, this file is both the shipped code and its Verus
//! proof; `lean/Playground/Montgomery.lean` proves the same code with
//! Aeneas. The lemmas are in `montgomery/proofs.rs`. The spec avoids `R⁻¹`: the result `r` is in `[0, q)` and
//! `r·2³² ≡ t (mod q)`.

use vstd::prelude::*;

// Proofs only: compiled by Verus, not by cargo.
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
use proofs::*;

verus! {

/// `2³²`.
pub open spec fn r32() -> int {
    0x1_0000_0000
}

/// Montgomery reduction modulo a fixed odd `q < 2³¹`.
pub struct Montgomery {
    q: u32,
    /// `-q⁻¹ mod 2³²`.
    qinv: u32,
}

impl Montgomery {
    /// `q·qinv ≡ -1 (mod 2³²)`.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& 1 < self.q < 0x8000_0000
        &&& (self.q as int * self.qinv as int) % r32() == r32() - 1
    }

    /// The modulus.
    pub closed spec fn modulus(self) -> int {
        self.q as int
    }

    /// A reducer modulo the odd `q`.
    pub fn new(q: u32) -> (r: Montgomery)
        requires
            q % 2 == 1,
            1 < q < 0x8000_0000,
        ensures
            r.modulus() == q,
    {
        // Newton: if q·x ≡ 1 (mod 2^k), then q·x·(2 - q·x) ≡ 1 (mod 2^2k).
        let x0 = q; // q·q ≡ 1 (mod 8) for odd q
        proof {
            assert(q & 1 == 1) by (bit_vector) requires q % 2 == 1;
            lemma_newton_start(q);
        }
        let x1 = x0.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x0))); // mod 2^6
        proof { lemma_newton(q, x0, 7) }
        let x2 = x1.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x1))); // mod 2^12
        proof { lemma_newton(q, x1, 0x3f) }
        let x3 = x2.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x2))); // mod 2^24
        proof { lemma_newton(q, x2, 0xfff) }
        let x4 = x3.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x3))); // mod 2^48
        proof {
            lemma_newton(q, x3, 0xff_ffff);
            assert((q * x4) as u32 == 1) by (bit_vector)
                requires ((q * x4) as u32) & ((0xff_ffff * 0xff_ffff + 2 * 0xff_ffff) as u32) == 1;
            lemma_negate(q, x4);
            lemma_wrapping_sub(0, x4);
            lemma_wrapping_mul(q, 0u32.wrapping_sub(x4));
        }
        Montgomery { q, qinv: 0u32.wrapping_sub(x4) }
    }

    /// `t·2⁻³² mod q`, for `t < q·2³²`.
    pub fn reduce(&self, t: u64) -> (r: u32)
        requires
            t < self.modulus() * r32(),
        ensures
            r < self.modulus(),
            (r as int * r32()) % self.modulus() == t as int % self.modulus(),
    {
        proof { use_type_invariant(self) }
        let m = (t as u32).wrapping_mul(self.qinv);
        let ghost (ti, qi, mi) = (t as int, self.q as int, m as int);
        proof {
            lemma_truncate(t);
            lemma_divisible(ti, qi, self.qinv as int, mi);
            // t + m·q < q·2³² + 2³²·q < 2⁶⁴.
            assert(ti + mi * qi < 2 * qi * r32()) by (nonlinear_arith)
                requires ti < qi * r32(), 0 <= mi < r32(), 0 < qi;
            assert(2 * qi * r32() <= r32() * r32()) by (nonlinear_arith)
                requires qi < 0x8000_0000, r32() == 0x1_0000_0000;
        }
        let s = t + m as u64 * self.q as u64;
        assert(s >> 32 == s / 0x1_0000_0000) by (bit_vector);
        let u = (s >> 32) as u32;
        proof {
            // u·2³² = s exactly, and u < 2q.
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s as int, r32());
            assert(u * r32() == s);
            assert(u < 2 * qi) by (nonlinear_arith)
                requires u * r32() == s, s < 2 * qi * r32(), r32() > 0;
        }
        let r = if u >= self.q { u - self.q } else { u };
        proof {
            // r·2³² = t + q·(m - k·2³²), k = 0 or 1.
            let k: int = if u >= self.q { 1 } else { 0 };
            assert(r * r32() == ti + qi * (mi - k * r32())) by (nonlinear_arith)
                requires r == u - k * qi, u * r32() == ti + mi * qi;
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(mi - k * r32(), ti, qi);
        }
        r
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_definition() {
        let mut seed: u64 = 12345;
        let mut next = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            seed
        };
        for q in [3u32, 7, 3329, 8_380_417, 65_537, 0x7fff_ffff] {
            let mo = Montgomery::new(q);
            assert_eq!(q.wrapping_mul(mo.qinv), u32::MAX, "q = {q}");
            let top = q as u64 * (1 << 32);
            for t in [0, 1, q as u64, top - 1] {
                let r = mo.reduce(t);
                assert!(r < q && ((r as u64) << 32) % q as u64 == t % q as u64, "t = {t}, q = {q}");
            }
            for _ in 0..10_000 {
                let t = next() % top;
                let r = mo.reduce(t);
                assert!(r < q && ((r as u64) << 32) % q as u64 == t % q as u64, "t = {t}, q = {q}");
            }
        }
    }
}
