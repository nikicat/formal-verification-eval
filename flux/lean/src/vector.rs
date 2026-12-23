//! What this crate assumes: these methods do what their signatures say,
//! where `get` and `put` are the Lean definitions in `lean_proofs/LeanProofs/
//! User/Fun`. (A push that runs out of memory, or past `isize::MAX` bytes, is
//! not modelled, as in Flux's own spec of `Vec`.)
use flux_rs::attrs::*;

defs! {
    use crate::{Arr, get, put};
}

#[opaque]
#[refined_by(elems: Arr<T>, len: int)]
#[invariant(0 <= len)]
pub struct Vector<T> {
    inner: Vec<T>,
}

#[trusted]
impl<T: Copy> Vector<T> {
    #[cfg(test)]
    pub fn from_vec(inner: Vec<T>) -> Self {
        Vector { inner }
    }

    #[cfg(test)]
    pub fn as_slice(&self) -> &[T] {
        &self.inner
    }

    #[spec(fn() -> Vector<T>{v: v.len == 0})]
    pub fn new() -> Self {
        Vector { inner: Vec::new() }
    }

    #[spec(fn(&Vector<T>[@a]) -> usize[a.len])]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[spec(fn(&Vector<T>[@a], i: usize{i < a.len}) -> T[get(a.elems, i)])]
    pub fn get(&self, i: usize) -> T {
        self.inner[i]
    }

    #[spec(fn(self: &mut Vector<T>[@a], i: usize{i < a.len}, x: T) ensures self: Vector<T>[{elems: put(a.elems, i, x), len: a.len}])]
    pub fn set(&mut self, i: usize, x: T) {
        self.inner[i] = x
    }

    #[spec(fn(self: &mut Vector<T>[@a], x: T) ensures self: Vector<T>[{elems: put(a.elems, a.len, x), len: a.len + 1}])]
    pub fn push(&mut self, x: T) {
        self.inner.push(x)
    }
}
