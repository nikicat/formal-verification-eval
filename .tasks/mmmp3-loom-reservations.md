---
status: todo
tags: [rust, concurrency]
---
# The reservation service in Rust under loom

## Goal
Port `ts/src/reservations.ts` to Rust: a shared store behind a lock, each
store call one lock acquisition, the handlers as threads. Check it with
loom (every interleaving of 2–3 handlers, on the real code), with the
three planted bugs of `ts/demo/`. Compare with fast-check's scheduler
(random, real code) and the tla-ts model (exhaustive, a model). Fills
loom's async and race-behind-locks cells in REPORT.md.
