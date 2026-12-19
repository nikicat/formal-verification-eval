---
status: todo
tags: [report, specs]
---
# Measure spec drift: mutate the specs, see what catches it

## Goal
Weaken each spec mechanically (drop a conjunct, add a precondition, flip
`<=` to `<`, make a precondition unsatisfiable) in each tool: Verus,
Lean, Gobra, LemmaScript, the PBT properties, the tla-ts invariants.
Record which checks catch each weakening: planted-bug demos, spec tests,
uniqueness theorems, the PBT properties, review only. Add a measured
"spec drift" row per approach to REPORT.md, with where each spec lives
and the countermeasures.
