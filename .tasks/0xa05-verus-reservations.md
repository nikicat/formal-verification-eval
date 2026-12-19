---
status: todo
deps: [Tmmmp3]
tags: [rust, concurrency]
---
# Verus on the Rust reservation service

## Goal
Prove the conservation invariant of the Rust reservation service (task
Tmmmp3) with Verus: each store call is atomic under the lock, so the
invariant across calls needs ghost state (per-handler tokens for the
stock taken but not yet reserved), as in the SPSC proof. Record the
effort, and whether the planted bugs fail the proof.
