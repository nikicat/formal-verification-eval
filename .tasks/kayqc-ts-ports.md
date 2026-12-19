---
status: todo
tags: [typescript]
---
# The Rust examples in TypeScript, and LemmaScript's number gap

## Goal
Port `isqrt`, Barrett, Montgomery and the BST to TypeScript, and run
LemmaScript (Dafny), tla-ts and fast-check on each, with the planted bugs
of `demo/`. Wrapping `u32` arithmetic must be emulated (`% 2**32`,
`Math.imul`, `>>> 0`): record what the integer-only model does with it.
Fills the LemmaScript and tla-ts cells of the bug-class table and
LemmaScript's deep-math cell.

Folded in (was task Tqv6zk): run the interval set with non-integer and
large bounds (`0.5`, `2**53`, `NaN`), via a test and tla-ts literal
bounds, to show what the integer-only Lean/Dafny model does not cover;
then try `lsc guard` (runtime `requires` checks) as the fix.
