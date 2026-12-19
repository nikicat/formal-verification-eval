---
status: todo
tags: [typescript]
---
# fast-check properties for the TypeScript interval set

## Goal
The specs of `ts/src/intervalSet.ts` as fast-check properties against a
bitmap, with a plain and an informed generator, run on `ts/src` and on the
planted bug in `ts/demo`, for parity with proptest and rapid in the
"Property-based testing" section.
