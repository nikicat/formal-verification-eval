---
status: doing
tags: [go, example]
---
# Perennial: the measurements Tj5apa left out

## Goal
Tj5apa proved `go/sorted` and `go/intervalset` with goose and Perennial
(`perennial/`), but left out several measurements that the other
verifiers have, so their cells in REPORT.md say "not measured":
- **Spec drift:** add Perennial's specs to `scripts/spec-mutations.py`,
  and contract tests if needed, as for Lean and Verus.
- **Cost of a change:** `go/intervalset` has no `RemoveRange`; port it
  from the Rust and measure what breaks and what is new.
- **The planted `InsertRange`:** only its pure merge step was attempted.
  Its heap proof (a linear scan and `append`) would show whether the bug
  is found in the code and not only in the step.
- **`go/arith`:** goose translates Barrett and Montgomery; prove them,
  next to Gobra's and Lean's proofs.
- **PR #1:** whether the Perennial proofs reject it.
