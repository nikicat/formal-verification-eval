---
status: todo
tags: [typescript, specs]
---
# A check against spec drift for LemmaScript

## Goal
`scripts/spec-mutations.py` found that LemmaScript catches none of the
three weakenings of `isqrt`'s contract in `ts/src/arith.ts`: `lsc regen`
merges an added `requires` into the hand-written Dafny, which still
verifies. Lean, Verus and Gobra catch them with a contract test (call the
function on a fixed input, prove the exact answer from the contract
alone; see EVALUATION.md, "Spec drift, measured"). Find LemmaScript's
equivalent, e.g. a TypeScript function with `//@ ensures` that calls
`isqrt(131072)` and `isqrt(2 ** 32 - 1)` and states the answers, proved
through `isqrt`'s contract by Dafny (and Lean, if the backend allows).
Then add the `lower_bound`-style "loosen a shared definition" mutation for
LemmaScript, which the first run left out, and rerun
`scripts/spec-mutations.py lemmascript`.

## Next
Check whether lsc lets one annotated function call another and use only
its contract (Dafny does so by default for non-`function` methods).
