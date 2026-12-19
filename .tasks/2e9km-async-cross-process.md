---
status: todo
tags: [typescript, concurrency]
---
# Async races across processes: the database's isolation level

## Goal
The reservation service's store makes each call atomic, like one
single-row operation. Two service instances on one real database add
multi-statement transactions and isolation levels (write skew under
read committed or snapshot isolation). Model a version of the service
that uses transactions instead of compare-and-set, check it under the
isolation levels a database offers (a TLA+ or tla-ts model of the
isolation level, and/or tests against Postgres), and record which
anomalies each check finds.
