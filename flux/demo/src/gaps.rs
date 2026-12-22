//! Wrong code that Flux accepts, so that the limits stated in REPORT.md are
//! checked too: `make flux-demo-check` fails if Flux starts to reject it.
use flux_rs::attrs::*;

/// Never returns, and so "returns `n + 1`": Flux does not check that loops end.
#[spec(fn(n: u32) -> u32[n + 1])]
pub fn hangs(n: u32) -> u32 {
    let mut i: u32 = 1;
    while i > 0 {
        i = 1;
    }
    0
}

/// The buggy `isqrt` of `../../../demo/src/lib.rs`, against its full spec,
/// with overflow checking as it is by default: off.
#[opts(check_overflow = "none")]
#[spec(fn(n: u32) -> u32{r: r * r <= n && n < (r + 1) * (r + 1)})]
pub fn isqrt_overflow_unchecked(n: u32) -> u32 {
    let mut lo: u32 = 0;
    let mut hi: u32 = n;
    while lo < hi {
        let mid = lo + (hi - lo + 1) / 2;
        if mid * mid <= n {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}
