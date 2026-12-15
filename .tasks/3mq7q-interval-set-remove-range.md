---
status: todo
tags: [example, lean, verus]
---
# Example: `remove_range` on IntervalSet (cost of changing code)

## Goal
Measure how proofs hold up when the code changes. Add
`IntervalSet::remove_range(a, b)`, which can split one range into two,
to the single annotated source (`src/interval_set.rs`). Record, per tool:
which existing proofs broke, how much was repair and how much was new
proof, and the time spent.
