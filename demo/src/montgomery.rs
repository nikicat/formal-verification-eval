//! The pre-verification version of `../../src/montgomery.rs`.
//!
//! BUG (wrong result): `new` stops Newton's iteration after three steps.
//! For odd `q`, `q` is its own inverse to 3 bits, and each step doubles
//! that, so three steps guarantee only 24 bits. The NTT-friendly primes the
//! test below uses (3329, 8380417) have `q ≡ 1` modulo a high power of 2, so
//! for them two or three steps already give all 32 bits, and the test
//! passes. For `q = 3` it does not: `reduce(1)` returns 0 instead of 1.
//! The test in `../../src/montgomery.rs` includes `q = 3` and finds it.

/// Montgomery reduction modulo a fixed odd `q < 2³¹`.
pub struct Montgomery {
    q: u32,
    qinv: u32,
}

impl Montgomery {
    /// A reducer modulo the odd `q`.
    pub fn new(q: u32) -> Montgomery {
        let x0 = q;
        let x1 = x0.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x0)));
        let x2 = x1.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x1)));
        let x3 = x2.wrapping_mul(2u32.wrapping_sub(q.wrapping_mul(x2)));
        // BUG: a fourth step is missing; x3 is only right modulo 2^24.
        Montgomery { q, qinv: 0u32.wrapping_sub(x3) }
    }

    /// `t·2⁻³² mod q`, for `t < q·2³²`.
    pub fn reduce(&self, t: u64) -> u32 {
        let m = (t as u32).wrapping_mul(self.qinv);
        let s = t + m as u64 * self.q as u64;
        let u = (s >> 32) as u32;
        if u >= self.q { u - self.q } else { u }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ntt_primes() {
        for q in [3329u32, 8_380_417] {
            let mo = Montgomery::new(q);
            for t in 0..10_000u64 {
                let r = mo.reduce(t);
                assert!(r < q && ((r as u64) << 32) % q as u64 == t % q as u64);
            }
        }
    }
}
