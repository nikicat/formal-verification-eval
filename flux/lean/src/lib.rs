//! `lower_bound`, `insert_sorted` and `IntervalSet` with their full specs,
//! which need quantifiers. Flux's SMT solver refuses those, so these
//! functions are proved in Lean: Flux turns each one into a proposition
//! (`lean_proofs/LeanProofs/Flux/VC/`, generated), and the hand-written proofs
//! are in `lean_proofs/LeanProofs/User/Proof/`. A loop invariant is an
//! existential there, and the proof has to supply it.
//!
//! These are transcriptions of `../../src`, on the vector of `vector.rs`,
//! because Flux's own `Vec` has a length but no elements. `tests.rs` compares
//! them with the shipped code on random inputs. What is assumed: the specs
//! in `vector.rs`, with the three Lean definitions in `User/Struct` and
//! `User/Fun`.
//!
//! As in SMT mode, Flux does not check that loops end.
#![allow(unused)]
extern crate flux_alloc;
extern crate flux_core;
use flux_rs::attrs::*;

#[cfg(test)]
#[path = "../../../src/lib.rs"]
mod code;
pub mod contract;
pub mod demo;
pub mod interval_set;
pub mod sorted;
#[cfg(test)]
mod tests;
pub mod vector;

include!("defs.rs");
