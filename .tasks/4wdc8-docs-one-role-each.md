---
status: todo
tags: [docs, report]
---
# One role per document: REPORT the verdict, EVALUATION the measurements, README the how-to

## Goal
README.md, EVALUATION.md and REPORT.md (~120 KB together) restate the same
conclusions, so every task edits all three and they drift apart (e.g. a
caveat updated in one and not the others). Give each one role: REPORT.md
the verdict and recommendations; EVALUATION.md the measurements, with
Findings and Recommendations reduced to links into REPORT.md; README.md
how to run each check, with a one-line pointer per example. Keep the
report page (`make report-page`) generated from REPORT.md.

## Decisions
- The role sentences at the top of README.md and EVALUATION.md already
  say this; the content does not yet follow.
