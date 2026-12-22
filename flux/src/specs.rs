// The specs of `isqrt` and `lower_bound` in the module `code`: the shipped
// file here, the buggy one in `demo/`. Included into both crate roots,
// because a detached spec names a module from where it is written.

// Shapes of facts Flux may try as loop invariants. These are hints: a wrong
// one is dropped, never assumed.
flux_rs::defs! {
    qualifier SquareBelow(lo: int, n: int) { lo * lo <= n }
    qualifier SquareAbove(hi: int, n: int) { n < (hi + 1) * (hi + 1) }
}

// `isqrt` in full. `lower_bound` only up to overflow, bounds and the range of the
// result: Flux's type of a slice knows its length, not its elements.
flux_rs::macros::detached_spec! {
    mod code {
        fn isqrt(n: u32) -> u32{r: r * r <= n && n < (r + 1) * (r + 1)};
        fn lower_bound(a: &[u32][@n], x: u32) -> usize{r: r <= n};
    }
}
