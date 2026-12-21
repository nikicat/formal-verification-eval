# Specification of the code under test

Write property-based tests for these functions from this document alone.
Each section gives the contract: what the caller must provide, and what
the function guarantees. The same functions exist in up to three
languages; the signatures follow.

## isqrt

The integer square root: for every `n` in `[0, 2^32)`, the largest `r`
with `r·r ≤ n`. It must return (not loop, not panic) for every such `n`.

- Rust: `sut::isqrt(n: u32) -> u32`
- Go: `s.Isqrt(n uint32) uint32`
- TypeScript: `impl.isqrt(n: number): number`, `n` an integer in `[0, 2^32)`

## lower_bound

Given `a` sorted in non-decreasing order (possibly empty, possibly with
repeated values) and any `x`, returns the first index `i` with
`a[i] ≥ x`, or `a.len()` if there is none. Every element before the index
is `< x`, every element from it on is `≥ x`. It must not panic.

- Rust: `sut::lower_bound(a: &[u32], x: u32) -> usize`
- Go: `s.LowerBound(a []uint32, x uint32) int`

## Barrett reduction

`x mod q` without a division at reduction time.

- Rust: `sut::barrett::Barrett::new(q: u32) -> Barrett`, for any `q` with
  `1 < q`; then `b.reduce(x: u32) -> u32` returns `x % q`, for every `x`.
- TypeScript (bigint): `impl.barrettM(q)`, for `1 < q < 2^32`, returns
  `⌊2^32 / q⌋`; `impl.barrettReduce(q, m, x)`, with `m = barrettM(q)` and
  `0 ≤ x < 2^32`, returns `x % q`.

## Montgomery reduction

For an odd modulus `q` with `1 < q < 2^31`, and `t` with `0 ≤ t < q·2^32`,
returns `r` with `0 ≤ r < q` and `r·2^32 ≡ t (mod q)`, that is,
`t·2^-32 mod q`.

- Rust: `sut::montgomery::Montgomery::new(q: u32) -> Montgomery`, then
  `m.reduce(t: u64) -> u32`.
- TypeScript (bigint): `impl.montgomeryQinv(q)` returns `qinv` with
  `0 ≤ qinv < 2^32` and `q·qinv ≡ −1 (mod 2^32)`;
  `impl.montgomeryReduce(q, qinv, t)`, with that `qinv`, returns `r` as above.

## Interval set

A set of integers stored as half-open ranges `[lo, hi)`. The ranges are
always kept

1. non-empty: `lo < hi`;
2. sorted, and neither overlapping nor touching: `r[k].hi < r[k + 1].lo`.

Inserting `[a, b)` adds exactly the integers `a ≤ x < b` (nothing if
`a ≥ b`); removing `[a, b)` removes exactly those. `contains(x)` is
membership. Values are in `[0, 2^32)`.

- Rust: `sut::interval_set::IntervalSet::<u32>::new()`;
  `s.insert_range(a: u32, b: u32)`; `s.contains(x: u32) -> bool`;
  `s.ranges() -> &[sut::interval_set::Range<u32>]`, each with public
  fields `lo` and `hi`. (No removal in Rust.)
- Go: `s.InsertRange(rs []intervalset.Range, a, b uint32) []intervalset.Range`
  returns the new set, and **requires `a < b`**: a call with `a ≥ b` is
  outside its contract; `s.Contains(rs, x uint32) bool`. `Range` has fields
  `Lo`, `Hi`. The empty set is `nil`. (No removal in Go.)
- TypeScript: values are immutable arrays of `{ lo: number; hi: number }`;
  `impl.insertRange(s, a, b)` and `impl.removeRange(s, a, b)` return the
  new set; `impl.contains(s, x)`. The empty set is `[]`.

## Binary search tree

A set of keys in `[0, 2^32)`.

- Rust: `sut::bst::Bst::new()`; `t.insert(k: u32) -> bool` adds `k` and
  returns whether it was not already there; `t.contains(k: u32) -> bool`.
- TypeScript: `type Tree = { kind: "leaf" } | { kind: "node"; key: number; left: Tree; right: Tree }`;
  `impl.empty()`; `impl.insert(t, x)` returns the tree with `x` added;
  `impl.contains(t, x)` is membership, by search. The tree must stay a
  search tree: at every node, every key in `left` is below `key` and every
  key in `right` is above it. `impl.has(t, x)` (whether `x` is anywhere in
  `t`) and `impl.bst(t)` (the search-tree order holds at every node) are
  exported as executable definitions of the spec, for use in tests.

## Infusion pump keypad (TypeScript only)

A UI reducer for the keypad of an infusion pump. The user types a number;
`enter` stores it as the rate (mL/h) or as the volume to infuse (mL),
whichever mode the pump is in; `mode` switches between the two.

```ts
type Mode = "rate" | "volume";
type State = {
  mode: Mode;
  entry: string;   // what is being typed, or "" between entries
  rate: number;
  volume: number;
  shown: string;   // the number on the display
  unit: string;    // the unit on the display
};
type Action = { kind: "digit"; d: number } | { kind: "mode" } | { kind: "enter" } | { kind: "clear" };
```

`impl.initial()` is the state at power-on: mode `"rate"`, no entry, both
stored values 0, showing `"0"` and `"mL/h"`. `impl.step(s, a)` returns the
next state. `impl.unitOf(mode)` is `"mL/h"` for rate and `"mL"` for volume.
`impl.MAX_DIGITS` is 3.

- `digit d` (`d` in 0..9): appends `d` to the entry, unless the entry is
  already `MAX_DIGITS` long, when it is ignored; a leading `"0"` is
  replaced. The display shows the entry.
- `enter`: with an entry, stores `Number(entry)` as the current mode's
  value, ends the entry, and shows the stored value. With no entry, nothing
  happens.
- `mode`: switches to the other mode. With an entry, the typed number stays
  on the display (and will be stored in the new mode); with none, the
  display shows the new mode's stored value.
- `clear`: ends the entry without storing it, and shows the current mode's
  stored value.

Safety requirement: **the unit on the display is always the unit of the
mode the pump is in**, so a number goes where the display says it will.
Between entries, the display shows the current mode's stored value.
