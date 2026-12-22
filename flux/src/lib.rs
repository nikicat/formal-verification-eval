//! Functions of `../src/lib.rs`, checked with [Flux](https://github.com/flux-rs/flux).
//!
//! Flux adds refinement types to Rust (`usize{r: r <= n}`) and lets an SMT
//! solver check them, inferring most loop invariants. `code` below is the
//! shipped file, unmodified: its specs are detached, in `specs.rs`. Two
//! proofs need changes to the code, so they are about transcriptions:
//! `lower_bound.rs` and `barrett.rs`, which `tests.rs` compares with the
//! shipped code on random inputs. What is assumed, not proved, is all
//! in `trusted.rs`.
//!
//! Flux does not check that loops end (see `demo/src/gaps.rs`).
#![allow(unused)]
extern crate flux_alloc;
extern crate flux_core;

#[path = "../../src/lib.rs"]
pub mod code;

pub mod barrett;
pub mod contract;
pub mod lemmas;
pub mod lower_bound;
#[cfg(test)]
mod tests;
pub mod trusted;

include!("specs.rs");

// Every index is in bounds, for any input, and it grows the vector by one. What it holds
// afterwards is not stated: that needs a fact about every index at once,
// and Flux's SMT mode has no unbounded quantifiers.
flux_rs::macros::detached_spec! {
    mod code {
        fn insert_sorted(v: &mut Vec<u32>[@n], x: u32) ensures v: Vec<u32>[n + 1];
    }
}
