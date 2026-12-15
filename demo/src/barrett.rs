//! The pre-verification version of `../../src/barrett.rs`.
//!
//! BUG (safety): `new` rounds `m = 2³² / q` up instead of down. Then the
//! estimate `quot = ⌊x·m / 2³²⌋` can be one too big, and `x - quot·q`
//! underflows: a panic in a debug build, a wrong answer in release. For
//! `q = 3329` (ML-KEM's modulus) every `x` below 2 173 836 is fine, and
//! `x = 2 173 836` fails. The hand-written test below misses it; the random
//! test in `../../src/barrett.rs` finds it.

/// Reduces `u32` values modulo a fixed `q > 1`.
pub struct Barrett {
    q: u32,
    m: u64,
}

impl Barrett {
    /// A reducer modulo `q`.
    pub fn new(q: u32) -> Barrett {
        // BUG: rounds up; Barrett's bound needs ⌊2³² / q⌋.
        Barrett { q, m: (0x1_0000_0000u64 + q as u64 - 1) / q as u64 }
    }

    /// `x mod q`.
    pub fn reduce(&self, x: u32) -> u32 {
        let xm = x as u64 * self.m;
        let quot = (xm >> 32) as u32;
        let r = x - quot * self.q;
        if r >= self.q { r - self.q } else { r }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_values() {
        let b = Barrett::new(3329);
        for x in 0..100_000 {
            assert_eq!(b.reduce(x), x % 3329);
        }
    }
}
