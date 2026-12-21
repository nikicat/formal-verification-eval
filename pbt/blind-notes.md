# Notes on the blind properties

All generators mix uniform values with values biased towards the edges of
the domain (0, small values, the top of `u32`, powers of two ± 2), because
uniform 32-bit values almost never hit them. Where a property can check
several inputs per case cheaply (Barrett, Montgomery, isqrt in TS), it does,
to make the most of TypeScript's 100 cases.

## isqrt (Rust, Go, TS)
Checks `r·r ≤ n < (r+1)²`, computed in 64-bit/bigint so the check itself
cannot overflow. Generator: edge values, perfect squares k² and k² ± 1 over
the whole root range (where off-by-one errors live), and roots near 65535,
where `(r+1)²` and float-sqrt rounding break 32-bit code.

## lower_bound (Rust, Go)
Compares with a linear scan for the first `a[i] ≥ x` (so also `i ≤ len`).
Generator: sorted vectors from tiny value domains (many duplicates), wider
domains and edge values (0, `u32::MAX`), including the empty vector; `x` is
an element or an element ± 1, a small value, or an edge value, so that `x`
is below, among, between, equal to and above the elements.

## Barrett (Rust, TS)
Checks `reduce(x) == x % q` for several `x` per `q`; in TS also
`barrettM(q) == ⌊2^32/q⌋`. Generator: `q` small, near powers of two (2^k,
2^k ± 1), near `2^32`, at or above `2^31`, or uniform; `x` edge values,
multiples of `q` ± 2, and the top few multiples of `q` plus any remainder
(where a one-step correction is most likely missing).

## Montgomery (Rust, TS)
Checks `0 ≤ r < q` and `r·2^32 ≡ t (mod q)` (in u128/bigint); in TS also
`qinv` in `[0, 2^32)` with `q·qinv ≡ −1 (mod 2^32)`. Generator: odd `q`
small, 2^k ± 1, just below `2^31`, or uniform; `t` small, just below the
bound `q·2^32`, uniform below it, multiples of `q`, and multiples of `2^32`
± 2 (where the intermediate `t + m·q` is largest / overflows 64 bits).

## Interval set (Rust, Go: insert; TS: insert and remove)
After every operation of a random sequence: every range non-empty, ranges
sorted and neither overlapping nor touching, the ranges equal exactly the
canonical ranges of a model (membership = the last operation covering x,
evaluated at all endpoints), and `contains` agrees with the model at every
endpoint ± 1, at 0, 1, `2^32−2`, `2^32−1` and a few random points. In TS
the input set must not be modified (the spec says values are immutable).
Generator: endpoints clustered in [0, 40), [1000, 1040) and the top 40
values, so ranges overlap, nest and touch; short ranges `[a, a+l)` with
l ≤ 3 (adjacency, empty ranges); some unordered pairs (`a ≥ b`, no-op).
In Go, where `InsertRange` requires `a < b`, every drawn range is
non-empty: pairs are ordered, an equal pair is widened by one, and short
ranges have length 1 to 4.

## Bst (Rust, TS)
Inserts a key sequence; Rust: `insert`'s return equals "was new" per a
`BTreeSet`, and `contains` matches the model on all keys ± 1 and edges after
each insert. TS: after each insert the tree is a search tree and its
in-order keys equal the model exactly (my own traversal, not `impl.bst` /
`impl.has`, so a defect there cannot mask one in `insert`), and `contains`
matches the model. Generator: keys from a small domain (duplicates) and
edge values, in random, ascending and descending order (degenerate trees).

## Pump (TS)
Runs a random action sequence from `initial()` against a model written from
the spec, comparing the whole state after each step; also checks the
safety rule (unit == unit of mode) and "between entries the display shows
the current mode's stored value" separately so their failures are named,
plus `initial()`, `unitOf` and `MAX_DIGITS`. Generator: long sequences (up
to 60) weighted towards digits, `mode` and `enter`, with extra `0` digits
(leading-zero rule), so entries span mode switches and hit the length limit.

## Ambiguities
- Pump: how a stored value is shown is not stated; I assume `String(value)`
  (consistent with initial `"0"`). An ignored digit is assumed to change
  nothing. Whether `step` may mutate its input is not stated; not checked.
- Pump: `mode` with entry `"0"` keeps `"0"` as the entry (it is an entry).
- Go `InsertRange` may or may not reuse/alter its input slice; the spec
  does not forbid it, so only the returned set is checked. TS is checked
  for immutability because the spec says values are immutable.
- TS BST: whether `insert` is persistent is unstated; not checked.
