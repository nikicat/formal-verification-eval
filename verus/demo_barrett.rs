//! The pre-verification `Barrett` of `demo/src/barrett.rs`, which rounds
//! `m = 2³² / q` up, under the contract of `src/barrett.rs` and its proof,
//! adapted to the rounded-up `m`. EXPECTED TO FAIL with one error, at the
//! assertion marked ✗.
use vstd::prelude::*;

verus! {

pub open spec fn two32() -> int {
    0x1_0000_0000
}

/// The Barrett bound, attempted with `m = ⌈2³²/q⌉`.
proof fn lemma_barrett_up(x: int, q: int, m: int)
    requires
        0 <= x < two32(),
        1 < q < two32(),
        m == (two32() + q - 1) / q,
    ensures
        0 <= x * m < two32() * two32(),
        0 <= x - (x * m / two32()) * q < 2 * q,
{
    let t = two32();
    // m·q < 2³² + q, and 2³² ≤ m·q.
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t + q - 1, q);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(t + q - 1, q);
    assert(t <= m * q < t + q) by (nonlinear_arith)
        requires t + q - 1 == q * m + (t + q - 1) % q, 0 <= (t + q - 1) % q < q;
    assert(0 <= m <= t) by (nonlinear_arith) requires t <= m * q < t + q, 1 < q, t == two32();
    assert(0 <= x * m < t * t) by (nonlinear_arith) requires 0 <= x < t, 0 <= m <= t,
        t == two32();
    let quot = x * m / t;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x * m, t);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(x * m, t);
    // Never too big. ✗ false: q = 3329, x = 2 173 836 gives quot·q = x + 1.
    assert(quot * q <= x) by (nonlinear_arith)
        requires x * m == t * quot + (x * m) % t, 0 <= (x * m) % t, m * q < t + q, 0 <= x,
            0 < q, 0 < t;
    assert(x < (quot + 2) * q) by (nonlinear_arith)
        requires x * m == t * quot + (x * m) % t, (x * m) % t < t, t <= m * q, 0 <= x < t,
            0 < q;
    assert(x - quot * q < 2 * q) by (nonlinear_arith) requires x < (quot + 2) * q;
}

pub struct Barrett {
    q: u32,
    m: u64,
}

impl Barrett {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& 1 < self.q
        &&& self.m == (two32() + self.q - 1) / self.q as int
    }

    pub closed spec fn modulus(self) -> int {
        self.q as int
    }

    pub fn new(q: u32) -> (r: Barrett)
        requires
            1 < q,
        ensures
            r.modulus() == q,
    {
        Barrett { q, m: (0x1_0000_0000u64 + q as u64 - 1) / q as u64 }
    }

    pub fn reduce(&self, x: u32) -> (r: u32)
        ensures
            r == x as int % self.modulus(),
    {
        proof {
            use_type_invariant(self);
            lemma_barrett_up(x as int, self.q as int, self.m as int);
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
