# formal-verification-eval

A small, end-to-end example of verifying Rust code in Lean 4 with
[Aeneas](https://github.com/AeneasVerif/aeneas), and of how a proof attempt
finds bugs that the unit tests miss.

The crate has three functions: `isqrt` (integer square root),
`lower_bound` (binary search on a sorted slice) and `insert_sorted` (insert
into a sorted `Vec` through `&mut`). The first two were first written with
bugs and with unit tests that pass. Trying to prove them correct failed at
four obligations. Each one was a real bug, and one of them had not been
planted.

CI checks the proofs on every pull request, next to the unit tests. A change
that passes the tests but breaks a proof fails the build, and the error
shows the exact fact that is no longer true.

The same functions and specs are also verified with
[Verus](https://github.com/verus-lang/verus), an SMT-based Rust verifier, for
comparison: see [Aeneas vs Verus](#aeneas-vs-verus); and, up to what its
types can say, with [Flux](https://github.com/flux-rs/flux) (see
[Flux: refinement types](#flux-refinement-types)). And in Go, with
[Gobra](https://github.com/viperproject/gobra) (see [Go: Gobra](#go-gobra))
and with goose and [Perennial](https://github.com/mit-pdos/perennial) (see
[Go: Goose and Perennial](#go-goose-and-perennial)).
The interval set is also checked in TypeScript, with LemmaScript and
tla-ts: see [TypeScript](#typescript). And the functions, the interval set
and a pump's keypad are ported to [Blood](https://blood-lang.org), a new
language with run-time contracts, property tests and a model checker of
its own: see [Blood](#blood). [REPORT.md](REPORT.md) is the
verdict: the approaches compared across languages, with property-based
testing as the baseline. [EVALUATION.md](EVALUATION.md) has the
measurements behind it, tool by tool and example by example.

## The pipeline

```
src/lib.rs ──Charon──► target/llbc/playground.llbc ──Aeneas──► lean/Playground/Funs.lean
  (Rust)     (rustc driver:   (LLBC, as JSON)        (OCaml:     (pure Lean functions
              MIR → LLBC)                              symbolic    in the Result monad)
                                                       execution)          │
                                                                           ▼
                                                     lean/Playground/Spec.lean
                                                     (specs + proofs, hand-written)
```

- **Charon** runs inside rustc and turns its MIR into LLBC (Low-Level Borrow
  Calculus): MIR with structured control flow (`loop`, `if`, `match`)
  instead of a control-flow graph, and with borrows kept explicit.
- **Aeneas** executes the LLBC symbolically, tracking every borrow, and
  emits pure functional Lean with no memory model. `&mut` becomes a value
  plus a "backward function", loops become `loop body state`, and every
  operation that can panic (overflow, underflow, division by zero,
  out-of-bounds indexing) becomes a `Result` that can be `fail`.
- **The Lean proofs** are about these pure functions, so they need no
  pointers or separation logic. The `step` tactic steps through one
  generated `let x ← op` at a time. Each step that can fail leaves a goal
  saying it does not, and `scalar_tac` (linear arithmetic over machine
  integers) closes most of those goals.

## What is proved

`lean/Playground/Spec.lean`, for every input:

| Function | Theorem | Says |
|---|---|---|
| `isqrt(n: u32) -> u32` | `isqrt.spec` | never panics, and returns `r` with `r² ≤ n < (r+1)²` |
| `lower_bound(a: &[u32], x: u32) -> usize` | `lower_bound.spec` | on a sorted slice: never panics, and returns `r ≤ len` with `a[i] < x` for `i < r` and `x ≤ a[i]` for `i ≥ r` |
| `insert_sorted(v: &mut Vec<u32>, x: u32)` | `insert_sorted.spec` | on a sorted `Vec` with room for one more element: never panics, leaves `v` equal to the old `v` with `x` inserted at its lower bound, and sorted |

Each loop is proved with `loop.spec_decr_nat`: an invariant that holds on
entry and is preserved by the loop body, plus a measure (`hi - lo`) that
decreases on every iteration. Decreasing measure means the loop terminates;
preserved invariant means the result is correct.

`insert_sorted.spec` reuses `lower_bound.spec` for its call to
`lower_bound`, the same way the Rust function reuses the Rust one. If
`lower_bound` stops meeting its spec, `insert_sorted`'s proof is no longer
backed by it either.

The `lower_bound` loop proof is written to survive changes to the code:
`step*` produces one goal per path through the loop body, and every goal is
closed by the same short list of tactics. Nothing in the proof refers to a
particular branch. If a change adds a branch whose result is correct, the
proof still goes through; if the result is wrong, the error names the one
fact that fails:

```
error: lower_bound: no proof for this part of the loop invariant
…
v_post : v = (↑a)[↑mid]!
h✝ : v = x
⊢ ∀ i < ↑mid, ↑(↑a)[i]! < ↑x
```

`make verify` also prints the axioms each theorem depends on. Only Lean's
standard three (`propext`, `Classical.choice`, `Quot.sound`) are allowed, so
a proof that compiles but rests on a `sorry` fails the check.

## How the proofs found the bugs

`demo/` holds the original crate. `lean/PlaygroundBuggy/Spec.lean` attempts
the same specs on it, following the same proof. `make demo`:

```
error: PlaygroundBuggy/Spec.lean:33:6: scalar_tac failed to prove the goal below.
⊢ ↑i + ↑1#u32 ≤ U32.max          -- isqrt:  hi - lo + 1 overflows   (n = u32::MAX)
error: PlaygroundBuggy/Spec.lean:38:6: scalar_tac failed to prove the goal below.
⊢ ↑mid * ↑mid ≤ U32.max          -- isqrt:  mid * mid overflows     (n = 131072)
error: PlaygroundBuggy/Spec.lean:84:4: scalar_tac failed to prove the goal below.
⊢ ↑1#usize ≤ ↑a.len              -- lower_bound: len - 1 underflows (a = [])
error: PlaygroundBuggy/Spec.lean:91:2: scalar_tac failed to prove the goal below.
⊢ ↑x ≤ ↑(↑a)[i]!                 -- lower_bound: hi starts at len-1 (a = [1,3,5], x = 9)
```

It then runs `demo/examples/counterexamples.rs`, which feeds those inputs to
the Rust code: three panics and one wrong answer (`2` instead of `3`).

The four failures show two kinds of bug:

- **Safety bugs** (three of them). These obligations come from the code
  alone: Aeneas inserts one for every `+`, `-`, `*`, `/` and index, whatever
  the spec says. You get a "can this panic?" check on every operation for
  free, and the first `isqrt` overflow was found this way without being
  looked for.
- **Functional bug** (the last one). This obligation comes from the spec:
  the code never panics there, it just returns the wrong index. Only a
  statement of what the function *should* return catches it.

To read a failure: the goal is the fact Lean needs, and the hypotheses
above it in the full output (`lake build PlaygroundBuggy`) are everything
known at that point. If the goal does not follow from them, try to build an
input that satisfies the hypotheses and breaks the goal. That input is your
counterexample.

## Aeneas vs Verus

Verus proves the same three functions, with the same specs, on
`src/lib.rs` itself. `verus/demo.rs` has the original buggy code under
those specs.
Both run in CI as their own job, next to the Lean one.

**How they differ.** Aeneas reads the unmodified crate, translates it into
Lean, and you prove the specs in separate files with tactics. Verus checks
Rust written inside `verus! { … }`: specs (`requires`/`ensures`), loop
invariants and proof hints are annotations on the code, and Z3 proves them.
In a normal build the macro erases them, so one file serves cargo, Charon
and Verus, as `src/interval_set.rs` (below) does too.

**Same bugs, found by both.** `make verus-demo`:

| Bug | Lean (Aeneas): unprovable goal | Verus |
|---|---|---|
| `hi - lo + 1` overflows | `⊢ ↑i + ↑1#u32 ≤ U32.max` | `possible arithmetic underflow/overflow` at `hi - lo + 1` |
| `mid * mid` overflows | `⊢ ↑mid * ↑mid ≤ U32.max` | the same, at `mid * mid` |
| `a.len() - 1` underflows | `⊢ ↑1#usize ≤ ↑a.len` | the same, at `a.len() - 1` |
| `hi` starts at `len - 1` | `⊢ ↑x ≤ ↑(↑a)[i]!` | `invariant not satisfied before loop` |

The early exit from PR #1 (return on any exact match) fails in both too.
Lean reports `⊢ ∀ i < ↑mid, ↑(↑a)[i]! < ↑x`. Verus reports
`postcondition not satisfied … at this exit: return mid`, and with
`--expand-errors` marks the same conjunct, `forall i < r ==> s[i] < x`, as
the one that fails.

**Concurrency: only Verus.** Aeneas translates sequential, safe Rust; it
has no model of threads or locks. `src/concurrent.rs` (Verus only) shares one sorted
`Vec` between threads behind `vstd::rwlock::RwLock`, whose lock carries an
invariant: the vector is sorted (and below a size cap). Verus checks the
invariant at every `release_write` and assumes it at every acquire, so
`concurrent_inserts`, which spawns a thread per element, is proved to return
a sorted vector, whatever the interleaving.

`verus/demo.rs` has the bug that sample was written to catch:
`insert_shared_racy` runs the binary search under the read lock, so readers
are not blocked, and takes the write lock only to insert. Another thread
can insert in between, and the position is stale. Verus rejects it at
`handle.release_write(v)`: `precondition not satisfied`, the lock invariant
`inv(v)`. Tests can miss it: it needs a writer to slip in between the two
locks. `demo/examples/race.rs` is the same code with `std::sync::RwLock`, run
under contention until it happens (on 8 threads, usually in the first
round):

```
$ cd demo && cargo run --release --example race
round 1: unsorted at index 201: 523 > 498 (len 400)
```

What the lock invariant cannot say: that every insert lands, or what the
result contains. That is a property of all the threads together, and needs
ghost state they share (`vstd::tokens`, or Verus's state machines).

Their effort, checking time and trusted base are compared in
[EVALUATION.md](EVALUATION.md#results-the-three-functions), and when to
pick which in [REPORT.md](REPORT.md#by-language).

## Flux: refinement types

`flux/` checks the same functions with
[Flux](https://github.com/flux-rs/flux) (UC San Diego and others), which
adds refinement types to Rust: `usize{r: r <= n}` is a `usize` that is at
most `n`. An SMT solver checks them, and most loop invariants are inferred.
The specs are *detached* (`flux/src/specs.rs`), so they are about the
shipped `src/lib.rs` as it is, and the same specs run on `demo/src/lib.rs`.

| | Proved | About |
|---|---|---|
| `isqrt` | the full spec, from one line and two hints for the loop invariant | the shipped file |
| `lower_bound`, `insert_sorted` | no overflow, every index in bounds; the range of the result, and the new length | the shipped file |
| `lower_bound` | the full spec | a transcription, `flux/src/lower_bound.rs` |
| Barrett reduction | the full spec | a transcription, `flux/src/barrett.rs` |

What a slice *contains* is hard to say in Flux: its SMT mode refuses an
unbounded `forall`. So `lower_bound`'s full spec is about one arbitrary
index, passed as an extra argument, and `insert_sorted` has none. The three
assumptions this takes are in `flux/src/trusted.rs`. `cargo test` compares
both transcriptions with the shipped code.

`flux/demo` has the planted bugs, all rejected: both `isqrt` overflows,
both `lower_bound` bugs, PR #1's, and Barrett's rounded-up `m`
(`make flux-demo`). `flux/demo/src/gaps.rs` is wrong code that Flux
*accepts*: a function that never returns, and the buggy `isqrt` with
overflow checking off, which is the default. See
[EVALUATION.md](EVALUATION.md#flux-refinement-types).

## Blood

`blood/fv` ports `isqrt`, `lower_bound`, the interval set and the pump's
keypad (`ts/src/pump.ts`) to [Blood](https://blood-lang.org) 0.0.23, a
systems language first released on 22 December 2026. Blood has no prover:
its `requires` and `ensures` are checked while the program runs, integer
overflow traps, and its `pkg/verify` explores every state of a model you
write, within a bound. Here:

- the functions carry their specs as `requires`/`ensures`;
- `props_tests.blood` has the proptest properties of `pbt/properties.rs`,
  with the same plain and informed generators, as Blood property tests;
- `pump_tests.blood` checks the pump in every reachable state, with the
  real reducer as the model's step, as `ts/src/pump.tla.ts` does, and
  replays a spec written apart from the reducer against it (`conform`).

`blood/demo` has the same bugs as `demo/` and `ts/demo/pump.ts`, and runs
copies of the same tests (`make blood-demo`, `make blood-demo-check`). See
[EVALUATION.md](EVALUATION.md#blood-contracts-properties-and-a-model-checker).

## Go: Gobra

`go/sorted` has the same functions in Go, with the same specs, plus
`SortedSet`: a sorted slice shared between goroutines behind a
`sync.Mutex` whose lock invariant says "sorted". They are verified with
[Gobra](https://github.com/viperproject/gobra) (ETH Zurich), an SMT-based
verifier for Go built on [Viper](https://www.pm.inf.ethz.ch/research/viper.html).
Specs are comments (`// @ requires …`), so `go build`, `go vet` and
`go test -race` see ordinary Go. Gobra runs with `--overflow`: every
operation on machine integers is checked.

`go/demo` has the original buggy code and the racy insert. `make gobra-demo`:

| Bug | Gobra |
|---|---|
| `hi - lo + 1` overflows | `Expression lo + (hi-lo+1)/2 might cause integer overflow` |
| `mid * mid` overflows | `Expression mid*mid <= n might cause integer overflow` |
| `hi` starts at `len - 1`, empty slice | `Loop invariant might not be established. Assertion lo <= hi` |
| `hi` starts at `len - 1` | `Loop invariant might not be established. Assertion x <= a[i]` |
| insert with a stale position | `Fold might fail. Assertion s.data[i] <= s.data[j]` (the lock invariant, at the second `Unlock`) |
| Barrett: `m` rounded up | `Postcondition might not hold` (`NewBarrett`: the invariant `m·q ≤ 2³²`), or, in about two runs in three with Z3 5.5.0, a timeout of `NewBarrett` |
| Montgomery: three Newton steps | usually a timeout: Z3 does not refute the goal, and Boogie's 60 s limit makes it `Verification of 'NewMontgomery…' timed out`; on GitHub's runners, at times, an error in `NewMontgomery` instead |

On an empty slice, the Rust bug is an underflow panic. In Go, `len(a) - 1`
is `-1`, since `len` is a signed `int`, and the loop happens to return the
right answer. Gobra still rejects the code, because the loop invariant is
false at entry. `go run ./demo/race` (in `go/`) reproduces the race, which
`go test -race` cannot catch: every access holds the lock, so there is no
data race, only a logic one.

About 130 lines of annotations, against Verus's 45: Go has no ownership
types, so every function states which memory it may read or write
(`acc(a, 1/4)`, a fractional permission). Gobra v26.09 also needed a
workaround for almost every function, each noted in the code; they are
listed in [EVALUATION.md](EVALUATION.md#gobra-v2609-the-problems-met).

## Go: Goose and Perennial

The same Go code again, proved with
[Perennial](https://github.com/mit-pdos/perennial) (MIT), a separation
logic for Go built on Iris, in Lean 4. `goose` translates each Go package
into GooseLang, Perennial's model of Go, in `perennial/FvEval/Code`;
`proofgen` writes the boilerplate about its types and functions in
`perennial/FvEval/GeneratedProof`. Both are generated: `make goose-gen`
regenerates them, and CI checks that the checked-in copies match. The
proofs are Lean files about the translation:

- `perennial/FvEval/Proof/Sorted.lean`: `Isqrt`, `LowerBound`,
  `InsertAt`, `InsertSorted` and `SortedSet` (`NewSortedSet`, `Insert`,
  `Snapshot`, under the `sync.Mutex`), with Gobra's specs.
- `perennial/FvEval/Proof/IntervalSet.lean`: `Contains`, `InsertRange`
  and `RemoveRange` for `go/intervalset`, which Gobra could not verify,
  with the specs of Lean and Verus: `Contains(x)` is membership, and
  `InsertRange` (`RemoveRange`) keeps the invariants and adds (removes)
  exactly `[a, b)`.
- `perennial/FvEval/Proof/Arith.lean`: `NewBarrett`, `Barrett.Reduce`,
  `NewMontgomery` and `Montgomery.Reduce` for `go/arith`, with the specs
  of its Gobra contracts, in core Lean (no Mathlib).
- `perennial/FvEval/Proof/SpecChecks.lean`: contract tests, as in
  `go/sorted/spec_checks.go`: `Isqrt(131072) = 362`,
  `Isqrt(MaxUint32) = 65535` and `LowerBound([3, 3, 3], 3) = 0`, proved
  from the specs alone.

A spec is a triple, `{{ P }} f(args) {{ RET r; Q }}`: if `P` holds and the
call returns `r`, then `Q` holds. It is partial correctness: a call that
never returns satisfies any triple. `make goose` builds the proofs and
checks that they use only Lean's standard axioms.

`perennial/FvEval/Demo/` has the attempts on the planted bugs, each failing
on a line marked ✗ (`make goose-demo`; `make goose-demo-check` checks
that the errors are exactly there):

| Bug | Perennial |
|---|---|
| `mid * mid` overflows | `uint.nat m * uint.nat m ≤ uint.nat n` is unprovable from `(m * m).toNat ≤ n.toNat` (the wrapped product) |
| `hi` starts at `len - 1` | the loop invariant at entry: `x ≤ a[i]` from `len - 1` on, and `0 ≤ len - 1` |
| insert with a stale position | the lock invariant at the second `Unlock`: `IsLowerBound vs' x pos` is needed, about the data now under the lock, and `pos` was found in the old data `vs` |
| `IntervalSet`: a touching range not merged | the merge loop's exit: `b < rs[j].Lo` is needed, and the planted loop stops at `b <= rs[j].Lo` (`counterexample`: `[0, 5)` into `[5, 10)` is invalid) |
| PR #1: `LowerBound` returns on any exact match (`go/demo/pr1`) | at the early return, everything before `mid` must be `< x`, and the invariant knows it only before `lo` |
| Barrett: `m` rounded up | `NewBarrett`'s invariant `m·q ≤ 2³²`, where only `m·q ≤ 2³² + q - 1` holds |
| Montgomery: three Newton steps | the negation needs `2³² ∣ q·x₃ - 1`; three steps give `2²⁴` |
| `hi - lo + 1` overflows at `MaxUint32` | **not found**: the loop never ends, and `wp_Isqrt_max_hangs` proves that call's triple with the postcondition `False` |

Each planted bug is the fixed code but for the bug, and each attempt is
the fixed proof. Sizes, effort and the problems met are in
[EVALUATION.md](EVALUATION.md#goose-and-perennial-a-second-verifier-for-go).

## Checking the specs

A proof shows that the code meets its spec, not that the spec says what
was meant. A spec can be too weak from the start, or an edit can weaken it
later, and every proof still passes. So each tool also has checks on the
specs themselves, run in CI with the proofs:

- **Uniqueness.** Each spec allows exactly one answer: at most one `r`
  has `r² ≤ n < (r+1)²`, at most one index splits a list into `< x` and
  `≥ x`, and so `insert_sorted`'s postcondition fixes the resulting
  vector. Any implementation that meets the spec therefore returns the same
  result as any other. A spec that got looser would break these theorems.
- **Spec tests.** On concrete inputs, the expected answer meets the spec
  and wrong answers do not, including the ones the bugs returned:
  `[3, 3, 3]` with `x = 3` must give `0` (PR #1 returned a later copy), and
  `[1, 3, 5]` with `x = 9` must give `3` (the off-by-one in `demo/` gave
  `2`).

| | Uniqueness | Spec tests |
|---|---|---|
| Lean | `lean/Playground/SpecChecks.lean`: three theorems, also in the axiom check | `example`s about `Sorted`, `IsLowerBound` and the `insert_sorted` postcondition |
| Verus | `src/spec_checks.rs`: three proof functions | `assert`s on `seq![…]` values |
| Flux | — | `flux/src/contract.rs`: `isqrt` on two inputs and `lower_bound` on `[3, 3, 3]`, proved from the specs alone |
| Gobra | `go/sorted/spec_checks.go`: two ghost lemmas | calls such as `r := LowerBound(a, 3)` then `assert r == 0`, proved from the contract alone |
| Perennial | — | `perennial/FvEval/Proof/SpecChecks.lean`: triples for calls on fixed inputs, proved by `wp_apply` of the spec alone |
| LemmaScript | — | `ts/src/arith.contract.ts`: `isqrt(131072) === 362` and `isqrt(4294967295) === 65535`, in a file that imports `isqrt`, so Dafny sees only its contract |

Gobra checks a call only against the callee's contract, so its spec tests
are ordinary Go functions, which `go test` also runs. It has no test for
`InsertSorted`: using that postcondition means naming the `k` of
`exists k` (`var k int :| …`), and Gobra timed out on it. The spec tests
also make `make gobra` slower: about 3 minutes instead of 30 s.

The checks were easy to state in all three tools. Lean needed short proofs,
mostly case splits. Verus needed only two `nonlinear_arith` hints for
`isqrt`. Gobra needed its multiplication lemma for `isqrt`, and was slow on
the spec tests.

## A type with invariants: `IntervalSet`

`src/interval_set.rs` is a set of values of any `T: Ord + Copy`, stored as
half-open ranges that are non-empty, sorted, and neither overlap nor touch. Lean
(`lean/Playground/IntervalSet.lean`) and Verus (`src/interval_set.rs`
itself) both prove that `contains(x)` is exactly membership, that
`insert_range(a, b)` keeps the three invariants and adds exactly `[a, b)`,
and that `remove_range(a, b)` keeps them and removes exactly `[a, b)`.
`remove_range` was added after the rest, to measure what a change costs:
which proofs broke, and how much was new (see EVALUATION.md).
Gobra could not verify the Go version (`go/intervalset/`, on `uint32`);
see [EVALUATION.md](EVALUATION.md). Perennial did, with the same specs:
see [Go: Goose and Perennial](#go-goose-and-perennial).

Both proofs are generic, and state what they need from `T`'s `Ord`:
- **Lean:** any `T` with a `LinearOrder`, under `LawfulOrd ord`: the Rust
  instance's `<`, `<=`, `>`, `>=` compute that order. `LawfulOrd.u32`
  proves it for `u32`.
- **Verus:** `obeys_cmp::<T>()`, vstd's statement that `T`'s comparisons are
  a total order, which vstd proves for the integer types. It is part of the
  type invariant, so only `new` requires it. The order laws the proofs use
  are proved once, in `src/interval_set/order.rs`.

**One file for cargo, Verus and Aeneas.** `src/interval_set.rs` is
written inside `verus! { ... }` and keeps only the code, its contracts and
loop invariants; each proof step is a one-line call to a lemma in
`src/interval_set/proofs.rs`. In a normal build the macro erases
everything that is not executable code, so `cargo` and Charon see plain
Rust (`vstd` is a dependency only for the macro). Imports and modules used
only by the proofs are behind `#[cfg(verus_keep_ghost)]`, which only Verus
sets. `make verus` checks `src/lib.rs`, and with it every module of `src/`.

The demo version (`demo/src/interval_set.rs`) does not merge a range that
starts exactly where the inserted one ends. Inserting `[5, 10)` then
`[0, 5)` leaves two touching ranges, and `contains(5)` then returns
`false`. Its hand-written test passes. Both proof attempts fail at the same
fact: when the merge loop stops, the next range must start after `b`
(Lean: `lean/PlaygroundBuggy/IntervalSet.lean`; Verus:
`verus/demo_interval_set.rs`, which reuses the lemmas of `proofs.rs`).

## Nonlinear arithmetic: Barrett reduction

`src/barrett.rs` computes `x mod q` the way cryptographic code does, with a
multiply and a shift instead of a division: `Barrett::new(q)` stores
`m = ⌊2³²/q⌋`, and `reduce(x)` estimates the quotient as `⌊x·m / 2³²⌋` and
corrects it at most once. Lean (`lean/Playground/Barrett.lean`) and Verus
(`src/barrett.rs` itself) prove `reduce(x) == x % q` for every `x: u32`
and `q > 1`, and that nothing overflows. The key fact in both is that the
estimate is never too big and at most one too small, from
`m·q ≤ 2³² < m·q + q`.

The demo version (`demo/src/barrett.rs`) rounds `m` up. Then the estimate
can be one too big and `x - quot·q` underflows; for `q = 3329` the first
such `x` is 2 173 836, so its test of every `x` below 100 000 passes. Both
proof attempts fail at "the estimate is never too big"
(`lean/PlaygroundBuggy/Barrett.lean`, `verus/demo_barrett.rs`).

## Modular arithmetic: Montgomery reduction

`src/montgomery.rs` computes `t·2⁻³² mod q` for odd `q < 2³¹`: `new(q)`
finds `q' = -q⁻¹ mod 2³²` with four Newton steps on wrapping `u32`
arithmetic, and `reduce(t)` adds the multiple of `q` that makes `t`
divisible by `2³²`, then shifts. Lean (`lean/Playground/Montgomery.lean`)
and Verus (`src/montgomery.rs`, lemmas in `src/montgomery/proofs.rs`)
prove that `q·q' ≡ -1 (mod 2³²)`, and that `reduce(t)` is below `q` with
`reduce(t)·2³² ≡ t (mod q)`.

Lean works in `ZMod (2^32)`, where wrapping arithmetic is ring arithmetic:
each Newton step squares the error `1 - q·x`, and `8 ∣ 1 - q²` for odd `q`.
Verus checks each Newton step by bit-blasting (`by (bit_vector)`), and
the divisibility with integer lemmas from vstd; see
[EVALUATION.md](EVALUATION.md).

The demo version (`demo/src/montgomery.rs`) stops after three Newton
steps. For the NTT-friendly primes its test uses (3329, 8380417) that
already gives all 32 bits, but for `q = 3` it gives 24, and `reduce(1)`
returns 0 instead of 1. Both proof attempts fail at that step
(`lean/PlaygroundBuggy/Montgomery.lean`, `verus/demo_montgomery.rs`).

## Ownership: a binary search tree

`src/bst.rs` is a binary search tree of `u32` keys. `contains` walks down
with a `&` cursor loop; `insert` recurses down through
`&mut Option<Box<Node>>` children. Lean (`lean/Playground/Bst.lean`) and
Verus (in the file) prove that the tree stays a BST, that `insert` adds
exactly the new key and reports whether it was new, and that `contains` is
membership.

The two tools model `&mut` differently. Aeneas removes it: the extracted
`insert_at` takes the subtree and returns the new one, and the caller puts
it back, so the Lean proof is a plain induction on the tree. Verus keeps
it, and the contract talks about `*old(cur)` and `*final(cur)`, the value
before the call and the one the caller sees once the borrow ends.

The idiomatic `insert` is a loop that moves a `&mut` cursor down the tree
and returns early when the key is already there. Aeneas translated that
loop as is, into a recursive function. Verus proved the loop body but not
the early `return`, until loop isolation was turned off
([verus#3731](https://github.com/verus-lang/verus/issues/3731)): then the
loop verifies as written (`verus/bst_loop.rs`), at about half again the
proof text of recursion. The shipped code recurses; see
[EVALUATION.md](EVALUATION.md).

The demo version (`demo/src/bst.rs`) has no case for a key that is already
there: a duplicate goes right, so the tree holds it twice and `insert`
reports it as new. Its test inserts distinct keys only. Both proof attempts
fail at "the key is above this node's key" in the right branch
(`lean/PlaygroundBuggy/Bst.lean`, `verus/demo_bst.rs`).

## Idiomatic Rust

`idioms/` is a separate crate of twelve small functions written the way
Rust is usually written: iterator chains, closures, `for` loops, `Option`
combinators, `?`, `sort_by_key`, a trait. `idioms/src/as_written.rs` has
them as written, `idioms/src/rewritten.rs` the loop versions a tool needed
instead. Verus verifies nine as written and the other three rewritten;
Lean proves four as written and six rewritten (`lean/Idioms/Spec.lean`).
Aeneas cannot translate all of `as_written.rs`, so `idioms/charon.args`
tells Charon which items to extract. The table is in
[EVALUATION.md](EVALUATION.md).

## Concurrency without a lock

`spsc/` is a lock-free single-producer, single-consumer ring buffer on
atomics, with two planted bugs (`spsc::planted`): a protocol bug (the
producer publishes a slot before writing it) and a memory-ordering bug
(`Relaxed` instead of `Release`). `make loom` checks the queue under every
interleaving with [loom](https://github.com/tokio-rs/loom);
`verus/spsc.rs` is the queue transcribed into Verus and proved (part of
`make verus`); `make spsc-demo` runs loom, a stress test and Verus on the
planted bugs. Only loom finds both: Verus's atomics have no memory
orderings, and the stress test runs on x86, which keeps stores in order.
Aeneas cannot translate the queue. See [EVALUATION.md](EVALUATION.md).

## TypeScript

`ts/src/intervalSet.ts` is the interval set's `contains`, `insertRange` and
`removeRange` in TypeScript, checked by two tools:
- **[LemmaScript](https://github.com/midspiral/LemmaScript)**, the
  TypeScript backend of [pdd-kit](https://github.com/githubnext/pdd-kit):
  the contracts are `//@` comments in the TypeScript. `lsc gen
  --backend=lean` writes `intervalSet.types.lean` and
  `intervalSet.def.lean` (generated: do not edit); the lemmas
  (`intervalSet.spec.lean`) and the proof (`intervalSet.proof.lean`) are
  hand-written Lean, on Velvet 2 and Mathlib. `lsc gen --backend=dafny`
  writes `intervalSet.dfy.gen`; `intervalSet.dfy` is the same with the
  hand-written Dafny proof added (`lsc regen` merges a new `.gen` into it),
  checked by Dafny 4.11.
- **[tla-ts](https://github.com/aidenybai/tla-ts)**:
  `intervalSet.tla.ts` imports the real code and model-checks every
  sequence of inserts and removes with bounds in 0..6 against an array of
  booleans.

`ts/demo/` is a copy with the bug of `demo/src/interval_set.rs`: tla-ts
finds it in two steps, and the proof of `src/` breaks on it at the same
fact as in Lean and Verus, in both backends. `make ts` and `make ts-demo` run them. pdd-kit's
own checks refuse the file; `ts/pdd/` is the version they accept, and
`ts/scripts/pdd-kit.sh` runs them, with pdd-kit's pinned tools. See
[EVALUATION.md](EVALUATION.md).

## Async TypeScript

`ts/src/reservations.ts` is a stock-reservation service over an async
store: `reserve` and `cancel` race at their `await`s on shared items and
reservations. It is checked three ways:
- **fast-check's scheduler** runs the real code and chooses when every
  store and payment call takes effect and returns
  (`reservations.check.ts`, run by `npm test`);
- **tla-ts** checks `reservations.tla.ts`, a hand-written model with one
  step per `await`, for every order of three handlers' steps (tla-ts
  skips async functions, so it cannot check the code itself);
- **LemmaScript** (Dafny) proves the pure step in `stock.ts` (it rejects
  `await`).

`ts/demo/reservations.*.ts` plant three bugs: a lost update, a reservation
written too early, and a missing compensation. `node demo/reservations.ts`
shows that the scheduler finds all three and an ordinary sequential test
only the last. `ts/demo/reservations.*.tla.ts` are the model with the
same bugs. `reservations.conformance.ts` ties the model to the code: it
runs the model in Node and the real handlers in lockstep, and fails when
they disagree (`node demo/conformance.ts` shows it catching a bug planted
on only one side). See [EVALUATION.md](EVALUATION.md#async-typescript-shared-entities).

`ts/src/orders.ts` is the same service on Postgres, where the races are
between transactions. `reserve` comes naive (read, decide, write back) or
locking (a row lock and a conditional `update`). `make ts-db` starts
Postgres in a container, and `make ts-db-check` runs each style under each
isolation level with fast-check's scheduler, one connection per
transaction. The naive style loses updates at read committed and breaks
the per-customer quota by write skew at repeatable read. `orders.tla.ts`
models the isolation levels and finds the same, and `make ts` checks it
per configuration. `make ts-db-check` also runs the model and Postgres in
lockstep (`orders.conformance.ts`): each statement must wait, abort or go
on in both alike.

`reservations/` is the same service in Rust, with threads for handlers.
`make reservations-loom` runs every interleaving of every pair of
handlers under loom, and finds each planted bug; `make
reservations-stress` runs the same bugs on real threads, which show them
in a few runs out of 100 000. `verus/reservations.rs` proves the same
service in Verus, for two handlers, with a ghost token per handler for the
stock it has in flight.

`ts/src/arith.ts` and `ts/src/bst.ts` are `isqrt`, Barrett, Montgomery
and the BST of `src/` in TypeScript, proved with LemmaScript (Dafny),
model-checked with tla-ts and tested with fast-check; `make ts-demo` runs
all three on the planted bugs. `arith.ts` also has Barrett and Montgomery
in `number`: Dafny proves both, and Montgomery is wrong at run time for
half of all inputs (the number gap; see EVALUATION.md).

## Property-based testing

`pbt/properties.rs` has the specs of `src/` as proptest properties, each
with a plain (uniform) and an informed generator. `cargo test` runs them
against the fixed crate; `make pbt-demo` against the planted bugs in
`demo/`, and reports which each generator finds. `make plausible-demo` runs
the same checks with Plausible on the extracted buggy Lean
(`lean/PlaygroundBuggy/Plausible.lean`). Together the generators find all
eight bugs the proofs found, but no single generator finds more than seven;
see [EVALUATION.md](EVALUATION.md).

On the Go side, `go/pbt/pbt.go` has the specs as rapid properties; `go
test` runs them against the fixed code, and `make go-pbt-demo` against
the planted bugs of `go/demo`, both with rapid and with Go's
coverage-guided fuzzer.

## A proved model

`model/` takes the approach of AWS Cedar: an executable Lean model of
`IntervalSet`, written for clarity (plain recursion over a list), with the
same properties proved about it, in core Lean only. Lean compiles it into
a program, and `pbt/differential.rs` checks the Rust code against it on
random operations. `make differential` runs that check on the fixed crate,
where the two must agree, and `make differential-demo` on the planted
bug. The model and its proofs are ~250 lines against ~400 for the proof of
the code, but the guarantee covers only the inputs the generator makes:
see EVALUATION.md, "A proved model instead of proved code".

## Layout

```
src/lib.rs                       the verified crate (with regression tests from the counterexamples)
demo/src/lib.rs                  the original, buggy crate
demo/examples/counterexamples.rs the bugs, run against the buggy crate
demo/examples/race.rs            the race of verus/demo.rs, reproduced with std threads
scripts/extract.sh               Charon + Aeneas for one crate
scripts/spec-mutations.py        weakens each spec in turn and records which checks notice
scripts/report-page/             the one-page summary of REPORT.md (make report-page): tables read from REPORT.md
lean/Playground/{Types,Funs}.lean   generated: do not edit
lean/Playground/Spec.lean        specs and proofs
lean/PlaygroundBuggy/…           generated from demo/, plus the failing proof attempt
lean/Playground/SpecChecks.lean  checks on the specs: uniqueness, spec tests
lean/CheckAxioms.lean            the axiom check run by `make verify`
src/concurrent.rs                Verus only: threads sharing the sorted Vec behind a lock with an invariant
src/spec_checks.rs               Verus only: checks on the Verus specs
verus/demo.rs                    the original buggy code under the Verus specs, and a racy insert
flux/src/lib.rs                  Flux: the shipped src/lib.rs as a module, and its detached specs…
flux/src/specs.rs                …those that flux/demo shares
flux/src/{lower_bound,barrett}.rs  transcriptions with full specs, and Barrett's lemmas.rs
flux/src/trusted.rs              everything these proofs assume
flux/src/contract.rs             contract tests; tests.rs compares the transcriptions with src/
flux/demo/                       the planted bugs under the same specs, and wrong code Flux accepts (gaps.rs)
blood/fv/                        Blood: isqrt, lower_bound, the interval set and the pump, with contracts…
blood/fv/*_tests.blood           …unit tests, properties, and pkg/verify models of the pump
blood/demo/                      the planted bugs; it runs copies of fv's tests
blood/blood-version, blood.sha256  the Blood release used locally and in CI, and its checksums
scripts/blood-setup.sh           installs it (make blood-setup)
scripts/blood-pbt.py             the properties on the planted bugs, 20 runs each (make blood-demo)
scripts/blood-demo-check.sh      checks that the demo fails exactly where expected
flux/flux-version                the Flux commit used locally and in CI
scripts/flux-setup.sh            builds it (make flux-setup)
scripts/flux-demo-check.sh       checks that the demo fails in exactly the expected functions
src/interval_set.rs              IntervalSet<T>: a set as sorted, disjoint ranges, with its Verus contracts…
src/interval_set/proofs.rs       …the Verus lemmas that prove them (compiled by Verus only)…
src/interval_set/order.rs        …and T's order, with the laws of a total order proved for it
demo/src/interval_set.rs         its buggy version
lean/Playground/IntervalSet.lean its Lean specs and proofs
verus/demo_interval_set.rs       the buggy version under the same contracts
src/barrett.rs                   Barrett reduction, with its Verus proof
demo/src/barrett.rs              its buggy version
lean/Playground/Barrett.lean     its Lean proof
verus/demo_barrett.rs            the buggy version under the same proof
src/montgomery.rs                Montgomery reduction, with its Verus contracts…
src/montgomery/proofs.rs         …and the lemmas that prove them (compiled by Verus only)
demo/src/montgomery.rs           its buggy version
lean/Playground/Montgomery.lean  its Lean proof
verus/demo_montgomery.rs         the buggy version under the same contracts and lemmas
src/bst.rs                       a binary search tree, with its Verus proof
demo/src/bst.rs                  its buggy version
lean/Playground/Bst.lean         its Lean proof
verus/demo_bst.rs                the buggy version under the same proof
verus/bst_loop.rs                its idiomatic `insert` loop, proved with loop isolation off
idioms/src/as_written.rs         twelve idiomatic functions, with Verus proofs for nine
idioms/src/rewritten.rs          the loop versions a tool needed instead
idioms/charon.args               the items Charon extracts for Lean
lean/Idioms/Spec.lean            the Lean proofs of what Aeneas extracts
pbt/properties.rs                the specs as proptest properties, with two generators each
pbt/blind.rs                     proptest properties written blind, from pbt/blind-spec.md alone (go/pbt/blind.go, ts/src/blind.check.ts)
pbt/blind-spec.md                the spec sheet the blind properties were written from; pbt/blind-notes.md, their author's notes
tests/pbt.rs                     runs them against the fixed crate
demo/examples/pbt.rs             runs them against the planted bugs, and reports
lean/PlaygroundBuggy/Plausible.lean  the same checks with Plausible, on the extracted buggy Lean
model/Model/IntervalSet.lean     a hand-written model of IntervalSet, and its proofs (core Lean)
model/Main.lean                  the compiled model: operations in, results out
pbt/differential.rs              the Rust IntervalSet against the compiled model
tests/differential.rs            runs it against the fixed crate (make differential)
demo/examples/differential.rs    runs it against the planted bug, and reports
spsc/src/lib.rs                  a lock-free SPSC ring buffer, and its planted bugs
spsc/tests/loom.rs               every interleaving of it, with loom
spsc/examples/stress.rs          a stress test of it and of its planted bugs
reservations/src/lib.rs          ts/src/reservations.ts in Rust, threads for handlers, and its planted bugs
reservations/tests/loom.rs       every interleaving of every pair of handlers, with loom
reservations/examples/stress.rs  the planted bugs on real threads, for comparison
verus/spsc.rs                    the ring buffer transcribed into Verus, and proved
verus/demo_spsc.rs               its protocol bug, rejected by Verus
verus/reservations.rs            reservations/ transcribed into Verus, proved with ghost tokens per handler
verus/demo_reservations.rs       its three planted bugs, each rejected by Verus
go/intervalset/intervalset.go    the Go version, with RemoveRange: Gobra could not verify it; Perennial did
go/intervalset/intervalset_test.go  inserts and removes, checked against a bitmap
verus/verus-version              the Verus release used locally and in CI
go/sorted/sorted.go              the same functions in Go, with Gobra specs and lemmas
go/sorted/concurrent.go          SortedSet: a sorted slice behind a mutex with a lock invariant
go/sorted/spec_checks.go         checks on the Gobra specs
go/sorted/sorted_test.go         Go tests (run with -race)
go/arith/                        Barrett and Montgomery reduction in Go, verified with Gobra and Perennial
go/demo/demo.go                  the original buggy code in Go, and a racy insert
go/demo/arith.go                 their planted bugs: m rounded up, three Newton steps
scripts/boogie-time-limit.sh     a time limit per goal for Gobra, whose false goals would run forever without it
go/z3-version, go/z3.sha256      the Z3 Gobra runs with (5.5.0; the image's 4.16.0 can segfault)
scripts/z3-setup.sh              installs it (make gobra-z3; make gobra does)
scripts/gobra-demo-check.sh      checks that the Go demo fails once per bug, where each bug is
go/demo/race/main.go             the race, reproduced with goroutines
go/pbt/pbt.go                    the Go specs as rapid properties, with two generators each
go/pbt/pbt_test.go               runs them against the fixed code
go/demo/intervalset/             InsertRange with the bug of demo/src/interval_set.rs, for go/demo/pbt and Perennial
go/demo/pr1/                     LowerBound as PR #1 changed it, for Perennial
go/demo/pbt/                     runs them against the planted bugs, with rapid and with Go's fuzzer
ts/src/intervalSet.ts            the interval set in TypeScript, with LemmaScript contracts
ts/src/intervalSet.{types,def}.lean  generated from it by lsc: do not edit
ts/src/intervalSet.spec.lean     the Lean lemmas the proof uses
ts/src/intervalSet.proof.lean    the Lean proof of the contracts
ts/src/intervalSet.dfy.gen       generated from it by lsc for Dafny: do not edit
ts/src/intervalSet.dfy           the same, with the hand-written Dafny proof
ts/src/intervalSet.tla.ts        the tla-ts model: every sequence of inserts, against a bitmap
ts/src/intervalSet.test.ts       its unit tests (node --test), and the number gap
ts/src/intervalSet.guarded.ts    generated by lsc guard: checks the requires at run time
ts/src/arith.ts                  isqrt, Barrett and Montgomery in TypeScript (bigint), with contracts
ts/src/arith.invariants.ts       the invariants shared by the two tla-ts models of arith.ts
ts/src/arith.wrong.tla.ts        wrong isqrts, which the invariant must reject (expected to report a violation)
ts/src/bst.ts                    the BST in TypeScript, immutable, with contracts
ts/src/{arith,bst}.dfy           their hand-written Dafny proofs (.dfy.gen: generated)
ts/src/{arith,bst}.check.ts      their fast-check properties, for the code and the demos
ts/src/{arith,bst}.tla.ts        their tla-ts models
ts/demo/{arith,bst}.*            the Rust demo's planted bugs in TypeScript; ports.pbt.ts runs fast-check on them
ts/src/reservations.ts           an async reservation service over shared entities
ts/src/stock.ts                  its pure step, proved with LemmaScript (Dafny)
ts/src/arith.contract.ts         contract tests for isqrt, proved from its contract alone
ts/src/orders.conformance.ts     the model of the isolation levels against Postgres, statement by statement
ts/pdd/src/intervalSet.ts        the interval set rewritten until pdd-kit's report and trust gate accept it (ts/scripts/pdd-kit.sh)
ts/src/intervalSet.check.ts      the interval set's specs as a fast-check property (intervalSet.test.ts, demo/ports.pbt.ts)
ts/src/pump.ts                   an infusion pump's keypad, a UI reducer; pump.tla.ts checks every key sequence
ts/demo/pump.ts                  the same with a mode-confusion bug: feature tests pass, tla-ts and fast-check find it
ts/scripts/dafny-failing.py      which Dafny declarations fail, for the demo check
ts/src/reservations.check.ts     the fast-check scheduler property, for the code and the demos
ts/src/reservations.test.ts      runs it against the real code (node --test)
ts/src/reservations.tla.ts       the tla-ts model: one step per await, three handlers
ts/src/reservations.conformance.ts  runs that model and the code in lockstep: catches drift
ts/demo/reservations.*.ts        the three planted bugs, in code and in the model
ts/src/orders.ts                 the reservations in Postgres transactions, naive or locking
ts/src/orders.check.ts           the scheduler property against Postgres, one connection per transaction
ts/src/orders.tla.ts             the tla-ts model of it under each isolation level
ts/scripts/orders-models.sh      checks that model once per configuration and invariant
ts/demo/orders.ts                runs the Postgres property per style and isolation level (make ts-db-check)
ts/demo/                         the same, with the planted bug: expected to fail
ts/Axioms.lean                   the axiom check run by `make ts`
perennial/                       goose + Perennial: a Lake project pinning Perennial (Lean 4)
perennial/FvEval/Code/           goose's translation of go/: do not edit (make goose-gen)
perennial/FvEval/GeneratedProof/ proofgen's boilerplate about it: do not edit
perennial/FvEval/Proof/          the proofs of go/sorted, go/intervalset and go/arith, and contract tests
perennial/FvEval/Demo/           the attempts on go/demo's planted bugs, each failing at a ✗
perennial/CheckAxioms.lean       #print axioms for every theorem (make goose)
scripts/goose-demo-check.sh      checks that the demo fails exactly at the ✗ lines
ts/scripts/vendor.sh             fetches LemmaScript and Velvet, pinned, into ts/.vendor/
.github/workflows/ci.yml         CI: tests, freshness of the generated Lean, proofs (Lean, Verus, Gobra, Perennial), demos
```

The generated files are checked in. After a change to the Rust code, run
`make extract`; the diff of `Funs.lean` shows what the proofs now have to
account for.

## Setup

Versions must match: the Aeneas binary, its Lean library (pinned in
`lean/lakefile.lean`) and Charon (pinned by Aeneas in `charon-pin`) all come
from one Aeneas commit, `b89ab1e`.

```sh
# Lean, via elan; the toolchain is picked up from lean/lean-toolchain
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# Aeneas and Charon. Quickest: the prebuilt binaries from the Aeneas nightly
# release for the pinned commit, as CI does (see .github/workflows/ci.yml):
#   gh release download nightly-2026.12.14-b89ab1e -R AeneasVerif/aeneas \
#     -p aeneas-linux-x86_64.tar.gz
# then point CHARON and AENEAS at the extracted binaries. Or build them
# (OCaml 5 via opam, Rust nightly via rustup):
git clone https://github.com/AeneasVerif/aeneas ~/src/aeneas
cd ~/src/aeneas && git checkout b89ab1eb38812ae8d668fae9974bbb92ca3eb37f
git clone https://github.com/AeneasVerif/charon ~/src/charon
(cd ~/src/charon && git checkout "$(tail -1 ~/src/aeneas/charon-pin)")
ln -s ~/src/charon ~/src/aeneas/charon
opam update
opam install ./src --deps-only        # in ~/src/aeneas
opam install ~/src/charon --deps-only  # charon-ml needs a few more
(cd ~/src/charon && make build-charon-rust)
(cd ~/src/aeneas/src && dune build) && mkdir -p ~/src/aeneas/bin \
  && cp ~/src/aeneas/src/_build/default/main.exe ~/src/aeneas/bin/aeneas

# Mathlib's prebuilt cache, then everything
cd lean && lake exe cache get && cd ..
make all
```

`scripts/extract.sh` looks for the binaries in `~/src/charon/bin` and
`~/src/aeneas/bin`; set `CHARON` and `AENEAS` to point elsewhere.

Verus is one download, plus the Rust toolchain its `version.json` names:

```sh
v=$(cat verus/verus-version)
mkdir -p ~/.local/share/verus/$v && cd ~/.local/share/verus/$v
gh release download "release/$v" -R verus-lang/verus -p "verus-$v-x86-linux.zip"
unzip verus-$v-x86-linux.zip
rustup toolchain install "$(jq -r .verus.toolchain verus-x86-linux/version.json | cut -d' ' -f1)"
cd - && make verus
```

`make verus` looks for it there; set `VERUS` to point elsewhere.

`make flux-setup` builds Flux at the commit in `flux/flux-version`, with
the nightly Rust it needs, into `~/.local/share/flux` (about 4 minutes);
then `make flux`. It is built from source because Flux deletes its dated
releases after 30 days.

`make blood-setup` installs the Blood release in `blood/blood-version`,
checked against `blood/blood.sha256`, into `~/.local/share/blood`; then
`make blood`. Blood needs Clang 16+ and lld on `PATH` (Debian:
`apt install clang lld`); the dev container has all three.

Gobra needs only Docker (or `make gobra CONTAINER=podman`): the Makefile
runs its container image, pinned by digest, and Go for the tests.

Perennial needs elan and Go: `make goose-tools` fetches Perennial at the
commit `perennial/lakefile.toml` pins and builds `goose` and `proofgen`
from it into `perennial/.lake/bin`; `make goose` then builds Perennial
(the first time, about 13 minutes) and the proofs.

TypeScript needs Node 26 and elan. `make ts-setup` fetches LemmaScript and
Velvet at pinned commits into `ts/.vendor/`, the npm packages, and
Mathlib's cache for `ts/` (its own Lean version, v4.35.0), and Dafny's
release build into `~/.local/share/dafny/` (needs `gh`); then `make ts`.
`make ts-db-check` needs Postgres: `make ts-db` runs it in a container
(Docker, or `CONTAINER=podman`), and `make ts-db-stop` stops it.

## CI

`.github/workflows/ci.yml` runs eight jobs:

- **Rust tests**: `cargo test` for both crates, and `make check-trusted`:
  the verified code may not use any of the verifiers' escape hatches
  (`trusted`/`assume`/`inhale` in Gobra, `external_body`/`assume`/`admit`
  in Verus, `sorry`/`axiom`/`native_decide` in Lean). Each of these makes a
  proof pass without checking it. Flux's three documented assumptions are
  allowed, in `flux/src/trusted.rs` only. In `blood/fv`, nothing may switch
  a check off (`@overflow(wrap)`, `std.Unsafe`, `@skip`).
- **Verus verification**: downloads the Verus release in
  `verus/verus-version` and its Rust toolchain, then `make verus` and
  `make verus-demo-check`.
- **Flux refinement types**: builds Flux (cached), then `make flux` and
  `make flux-demo-check`.
- **Gobra verification (Go)**: `make gobra` (`go vet`, `go test -race`,
  Gobra on `go/sorted`) and `make gobra-demo-check`.
- **Goose and Perennial (Go)**: `lean-action` builds `perennial/`
  (Perennial, cached, then the proofs); `make goose-tools goose-gen` must
  reproduce the checked-in translations; `make goose` (standard axioms
  only) and `make goose-demo-check`.
- **Lean verification (Aeneas)**:
  - downloads `aeneas`, `charon` and `charon-driver` from the Aeneas nightly
    release built from the pinned commit (nothing is compiled), and installs
    the nightly Rust toolchain `charon-driver` loads;
  - `make check-fresh`: regenerating the Lean from the Rust must reproduce
    the checked-in files, so the proofs are about the code as it is;
  - [`lean-action`](https://github.com/leanprover/lean-action): installs
    Lean, fetches Mathlib's build cache, and runs `lake build`, which checks
    the proofs;
  - `make verify` (no `sorry`, standard axioms only) and `make demo-check`
    (the buggy crate still fails with its eight errors);
  - `make differential differential-demo-check`: the proved model of
    `model/` agrees with the Rust code, and still finds the planted bug.

- **TypeScript (LemmaScript, tla-ts)**: the npm packages and
  `ts/scripts/vendor.sh` and Dafny, then `lean-action` on `ts/`, `make ts`
  (tests and the scheduler property, type check, the generated Lean and
  Dafny are fresh, no `sorry`, the Dafny proofs, the tla-ts models) and
  `make ts-demo-check` (every planted bug is still found, by each tool
  that should find it), and `make ts-db-check` against a Postgres service
  container (each isolation level allows exactly the anomalies it should).
- **Blood**: Clang and lld, the pinned release (`make blood-setup`), then
  `make blood` (unit tests, the properties at 2 000 cases each, the pump's
  models) and `make blood-demo-check`.

To bump Aeneas, pick a commit that has a
[nightly release](https://github.com/AeneasVerif/aeneas/releases), set it in
`lean/lakefile.lean`, run `lake update aeneas` in `lean/`, then
`make extract verify`.

## Limits

- **What is trusted.** The proofs are about Aeneas's translation of the
  code. Trusted: rustc's MIR, Charon, Aeneas (its translation is
  formalized on paper, not verified), Lean's model of Rust's primitive
  operations in the Aeneas library, and the Lean kernel.
- **The proof is only as good as the spec.** `lower_bound.spec` assumes the
  slice is sorted. On unsorted input it promises nothing, although
  memory safety does not depend on sortedness.
- **The models of the standard library can be stricter than Rust.**
  Aeneas's `Vec::insert` fails on `index == len`, which Rust allows. A
  stricter model never makes a false proof go through, but it can make a
  true one impossible. `insert_sorted` shifts elements by hand for this
  reason.
- **The supported Rust subset** grows with every Aeneas release. Plain
  loops, slices, `Vec`, structs, enums, traits and `&mut` work. Iterator
  chains and closures are partially supported; `unsafe` and interior
  mutability are not. This repo sticks to `while` loops and indexing.
