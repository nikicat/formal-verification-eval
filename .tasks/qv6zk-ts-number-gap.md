---
status: todo
tags: [typescript]
---
# Show LemmaScript's number gap concretely

## Goal
Run the interval set with non-integer and large bounds (`0.5`, `2**53`,
`NaN`), via a test and/or tla-ts literal bounds, to show what the
integer-only Lean/Dafny model does not cover. Then try `lsc guard`
(lemmascript-guard, runtime `requires` checks) as the fix, and write it up.
