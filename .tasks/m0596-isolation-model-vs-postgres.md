---
status: todo
tags: [typescript, concurrency]
---
# Check the isolation-level model against Postgres, statement by statement

## Goal
`ts/src/orders.tla.ts` models both the application and the database's
isolation levels; it agrees with Postgres on which anomalies each level
allows, but nothing checks that it agrees statement by statement, as
`reservations.conformance.ts` does for the in-memory store. Drive two
real transactions in lockstep with the model's walks (a statement the
model says waits must block in Postgres, detected by a timeout; an
abort must be a 40001/40P01), and see where they differ. Expected:
serializable differs by design (the model aborts more than SSI), so
either model SSI or record which differences are allowed.
