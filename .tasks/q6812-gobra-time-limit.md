---
status: todo
tags: [go, ci]
---
# A time limit for Gobra's proofs in CI

## Goal
Gobra's Carbon backend sets no time limit, and Z3 cannot refute some
nonlinear goals: a false goal makes Gobra run forever rather than fail.
`make gobra-demo-check` already runs Boogie with a 60 s limit per goal
(`scripts/boogie-time-limit.sh`), but `make gobra` does not, so a proof
broken by an edit to `go/arith` would hang CI until the job's own
timeout, with no hint of where. Decide whether `make gobra` should use the
same wrapper (the slowest goal of `go/sorted` and `go/arith` must stay well
under the limit: measure it), and how a timeout shows in the output (as an
internal error with no source position).

## State
The wrapper works with both the published Gobra image and the dev
container's (`.devcontainer/gobra`), whose Boogie is also at
`/boogie/Boogie`.
