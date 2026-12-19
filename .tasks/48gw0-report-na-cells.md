---
status: todo
tags: [report]
---
# Relabel the report's "Not tried" cells that cannot apply

## Goal
In REPORT.md and the report page, a cell is "Not tried" only where the
experiment is possible and not yet done. Cells where the approach cannot
apply become "n/a" with the reason: loom on sequential bugs (it explores
thread schedules), provers on "input outside the model" (Rust and Go
integers are exact), Lean/Verus/Gobra on database anomalies (no database
model), Gobra's cost of a change (no IntervalSet proof to change), and
Aeneas/Verus on async Rust once their docs confirm no `async` support.
