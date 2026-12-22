//! `../../src/barrett.rs`, transcribed: `reduce(x) == x % q`, and nothing
//! overflows. The transcription adds the calls to `lemmas`, which a
//! detached spec cannot; `tests.rs` compares it with the shipped code.
use crate::lemmas::*;
use flux_rs::attrs::*;

#[refined_by(q: int, m: int)]
#[invariant(1 < q && m * q <= 4294967296 && 4294967296 < m * q + q)]
pub struct Barrett {
    #[field(u32[q])]
    q: u32,
    #[field(u64[m])]
    m: u64,
}

impl Barrett {
    #[spec(fn(q: u32{1 < q}) -> Barrett{b: b.q == q})]
    pub fn new(q: u32) -> Barrett {
        Barrett { q, m: 0x1_0000_0000u64 / q as u64 }
    }

    #[spec(fn(&Barrett[@b], x: u32) -> u32[x % b.q])]
    pub fn reduce(&self, x: u32) -> u32 {
        product_fits(x, self.q, self.m);
        let xm = x as u64 * self.m;
        let quot = (xm >> 32) as u32;
        never_too_big(x, self.q, self.m, quot);
        at_most_one_too_small(x, self.q, self.m, quot);
        let r = x - quot * self.q;
        if r >= self.q {
            remainder_unique(x, self.q, quot + 1);
        } else {
            remainder_unique(x, self.q, quot);
        }
        if r >= self.q { r - self.q } else { r }
    }
}
