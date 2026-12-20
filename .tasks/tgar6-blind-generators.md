---
status: todo
tags: [pbt, report]
---
# PBT generators written without knowing the bugs

## Goal
Every PBT generator here was written knowing where the planted bugs are,
a best case that both REPORT.md and EVALUATION.md give as a caveat. Have
a fresh agent, given only the specs and the public API (not `demo/`, the
proofs or the existing generators), write proptest, rapid and fast-check
properties and generators for the same code. Run them on the planted
bugs and report what they find next to the informed generators, to turn
the caveat into a measurement.
