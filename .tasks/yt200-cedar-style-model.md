---
status: todo
tags: [example, lean]
---
# Cedar-style: proved Lean model plus differential testing

## Goal
Compare "proved model + differential testing" (the approach of
`symbiosis/sybtc-conformance` and AWS Cedar) with "proved code" on one
example. Write a hand-written executable Lean model of `IntervalSet`, prove
the same properties about it, and differentially test the Rust against
the compiled model on random operation sequences. Record the proof size
and effort next to the Aeneas proof, and which planted bugs in `demo/` the
differential testing finds and which it misses.
