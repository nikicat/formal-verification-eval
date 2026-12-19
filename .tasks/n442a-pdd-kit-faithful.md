---
status: todo
tags: [typescript]
---
# pdd-kit on its own terms

## Goal
Pin pdd-kit's versions (lsc 0.6.19, Lean 4.34) in a copy of `ts/`, and
rewrite the interval set until `pdd-kit tool lemmascript report` and
`trust` accept it. Measure how far the code moves from idiomatic
TypeScript. Optionally run its agent workflow (pdd-plan / pdd-prove) on a
scratch copy: that installs pdd-kit into Claude Code, so ask first.

## Ruled out
- Plain `Math.max(0, f(...))` for an index from a helper: satisfies the
  computed-key rule, not the nat rule (see EVALUATION.md).
