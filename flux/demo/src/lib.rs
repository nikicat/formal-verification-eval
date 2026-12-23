//! The planted bugs under the specs of `../src`: expected to fail. `code`
//! is `../../demo/src/lib.rs`, unmodified. `gaps.rs` is the opposite: wrong
//! code that Flux accepts.
#![allow(unused)]
extern crate flux_alloc;
extern crate flux_core;

#[path = "../../../demo/src/lib.rs"]
pub mod code;
#[path = "../../src/lemmas.rs"]
pub mod lemmas;
#[path = "../../src/trusted.rs"]
pub mod trusted;

pub mod barrett;
pub mod contract;
pub mod gaps;
pub mod lower_bound;
pub mod pr1;

include!("../../src/specs.rs");
