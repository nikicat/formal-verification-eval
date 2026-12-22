//! Everything the proofs of this crate assume, beyond Flux and its specs of
//! `core` and `alloc`. `scripts/check-trusted.sh` allows these three items
//! here, and none anywhere else.
use flux_rs::attrs::*;

defs! {
    // The elements of a slice, as a function of the index.
    opaque sort Arr;
    fn at(a: Arr, i: int) -> int;

    // 1. The definition of "sorted", as an axiom: written as a `forall`, it
    // would be refused outside Flux's Lean mode.
    fn sorted(a: Arr, n: int) -> bool;
    axiom SortedDef(a: Arr, n: int, i: int, j: int) {
        (sorted(a, n) && 0 <= i && i <= j && j < n) => at(a, i) <= at(a, j)
    }

    // 2. A shift right by 32 is a division by 2³². Flux knows nothing about
    // shifts of integers.
    property ShrIsDiv[>>](x, y) { y == 32 => [>>](x, y) == x / 4294967296 }
}

/// A slice whose elements the specs can name: `&[u32]` in Flux has only a
/// length.
#[opaque]
#[refined_by(elems: Arr, len: int)]
#[invariant(0 <= len)]
pub struct Slice<'a> {
    inner: &'a [u32],
}

// 3. These two methods do what their signatures say.
#[trusted]
impl<'a> Slice<'a> {
    #[cfg(test)]
    pub fn new(inner: &'a [u32]) -> Self {
        Slice { inner }
    }

    #[spec(fn(&Slice[@a]) -> usize[a.len])]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[spec(fn(&Slice[@a], i: usize{i < a.len}) -> u32[at(a.elems, i)])]
    pub fn get(&self, i: usize) -> u32 {
        self.inner[i]
    }
}
