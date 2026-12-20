---
status: todo
tags: [typescript]
---
# Port removeRange to TypeScript and re-prove

## Goal
Add `removeRange` to `ts/src/intervalSet.ts` (generalizing the splice, as in
`src/interval_set.rs`) and bring the LemmaScript proofs (Lean and Dafny) and
the tla-ts model back to green. Record which proofs
broke and how much was new, like the "Changing the code" table in
EVALUATION.md.
