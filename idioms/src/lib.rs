//! How much idiomatic Rust each verifier accepts.
//!
//! `as_written` has twelve small functions written the way Rust is usually
//! written: iterator chains, closures, `for` loops, `Option` combinators,
//! `?`, `sort_by_key`, a trait. `rewritten` has the loop versions that a tool
//! needed instead. Verus checks the `verus!` blocks of both files; Lean proves
//! what Aeneas extracts from them (`lean/Idioms/Spec.lean`, with the list of
//! extracted functions in `charon.args`). EVALUATION.md has the tally.

pub mod as_written;
pub mod rewritten;
