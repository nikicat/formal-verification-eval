---
status: todo
tags: [typescript, dafny]
---
# Dafny: `montgomeryQinv` is fragile on arm64

## Goal
`make ts` fails in the dev container on arm64: Dafny's verification of
`montgomeryQinv` and `QinvCorrect` in `ts/src/arith.dfy` times out after
30 s. CI (amd64) passes. With `--verification-time-limit 300`,
`QinvCorrect` passes in ~44 s, and `montgomeryQinv` fails: the
precondition of the third `newtonStep` call (`0 <= x2`) "could not be
proved". Each nested call needs the bounds of the previous `wrap`, a
nonlinear fact Z3 re-derives at every level; the arm64 Z3 is 4.12.1 built
from source, not the release binary. Make the proof robust: e.g. give
`newtonStep` (or `wrap`) its bounds in a form callers get for free, so
the chain needs no nonlinear step. Then record the time per goal.
