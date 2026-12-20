---
status: todo
tags: [typescript, ci]
---
# make ts: check only generated files for staleness

## Goal
`make ts` regenerates the LemmaScript output, then runs
`git diff --exit-code -- ts/src ts/demo`. That diff covers hand-written
files too, so any uncommitted edit under `ts/` fails the target with
"generated Lean, Dafny or guard is stale", and the steps after it (the
tla-ts models) never run. Limit the diff to the generated files
(`*.def.lean`, `*.types.lean`, `*.spec.lean`, `*.dfy.gen`, the merged
`*.dfy`, `*.guarded.ts`), so `make ts` works on a dirty tree and still
fails in CI when a generated file is stale.

## State
Met while adding the wrong-isqrt checks (task Tj5gt7 follow-up): the
work had to be committed before `make ts` would run to the end.
