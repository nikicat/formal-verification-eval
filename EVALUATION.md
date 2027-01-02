# Evaluation: formal verification in Rust, Go and TypeScript

Verifiers, model checkers and property-based testing, applied to the same
code:

- **Functions:** `isqrt`, `lower_bound` and `insert_sorted`, with the same
  specs in each tool.
- **A concurrent version:** a sorted collection shared between threads
  behind a lock.
- **A type with invariants:** `IntervalSet`, a set of `u32` stored as
  sorted, disjoint, non-touching ranges (see below).
- **Arithmetic:** Barrett and Montgomery reduction, in Rust and Go.
- **Ownership:** a binary search tree that writes through `&mut`.
- **Idiomatic Rust:** twelve snippets, as written and rewritten.
- **Lock-free code:** an SPSC ring buffer, under loom and Verus.
- **TypeScript:** the interval set and the Rust examples again, proved
  with LemmaScript (Lean and Dafny backends) and model-checked with
  tla-ts (see below).
- **Async TypeScript:** a reservation service over shared entities, with
  races at its `await`s, checked with fast-check's scheduler and a tla-ts
  model, and ported to Rust for loom and Verus; and the same service on
  Postgres, per isolation level (see below).
- **Property-based testing:** proptest, Plausible, rapid and Go's fuzzer
  on the planted bugs, as the baseline.
- **Checks:** every toolchain runs in CI, and each has a demo with the
  original bugs that must keep failing.

How the pieces fit is in the [README](README.md). This page has the
measurements, as of December 2026; the verdict across languages is in
[REPORT.md](REPORT.md).

## Tools and versions

| | Language | Approach | Version used |
|---|---|---|---|
| [Aeneas](https://github.com/AeneasVerif/aeneas) + Lean 4 | Rust | Charon extracts the Rust; Aeneas translates it into pure Lean functions; you prove the specs in Lean with tactics. | Aeneas `b89ab1e` (nightly release), Lean v4.36.0 |
| [Verus](https://github.com/verus-lang/verus) | Rust | Specs, invariants and proof hints are annotations on the Rust code (inside `verus! {}`); Z3 proves them. | 0.2026.12.13 |
| [Flux](https://github.com/flux-rs/flux) | Rust | Refinement types on function signatures, attached or detached; liquid-fixpoint infers loop invariants from templates, and Z3 checks them. | `94a2273` (December 17, 2026), liquid-fixpoint 0.9.6.3.9, Z3 4.15.3 |
| [Gobra](https://github.com/viperproject/gobra) | Go | Specs are Go comments (`// @ …`); Gobra encodes them into Viper; Z3 (via Silicon) or Boogie (via Carbon) proves them. | v26.09, Carbon backend |
| [Goose](https://github.com/goose-lang/goose) + [Perennial](https://github.com/mit-pdos/perennial) | Go | goose translates the Go into GooseLang, a model of Go in Lean 4; you prove Iris separation-logic triples about it, with Perennial's tactics. | Perennial `24604b5` (its Lean 4 port, with goose), Lean v4.37.0 |
| [LemmaScript](https://github.com/midspiral/LemmaScript) | TypeScript | Specs are `//@` comments; `lsc` translates the file into Lean (Velvet 2) or Dafny; you prove the obligations. | 0.6.23, Lean v4.35.0 |
| [pdd-kit](https://github.com/githubnext/pdd-kit) | Rust, TypeScript, C, C#, Lean | An agent workflow around Verus, LemmaScript, Pulse and TLA+, plus checks of what each one trusts. | `6f0c5da` (source), tools only: its report and trust gate, with its pinned tools |
| [tla-ts](https://github.com/aidenybai/tla-ts) | TypeScript | Translates the code into TLA+ and model-checks it, within bounds. | 0.0.22 |
| [Blood](https://blood-lang.org) | Blood | A new systems language: `requires`/`ensures` checked at run time, integer overflow traps, property tests with shrinking, and `pkg/verify`, an explicit-state model checker over models written in Blood. No prover. | 0.0.23 (December 25, 2026), Clang 19 |
| [fast-check](https://fast-check.dev) | TypeScript | Property-based testing; its scheduler controls the order in which promises resolve. | 4.11.0 |
| [PostgreSQL](https://www.postgresql.org) | SQL | The database the transactional version runs against, per isolation level. | 18.7, image pinned by digest |

## Results: the three functions

| | Aeneas + Lean | Verus | Gobra | Goose + Perennial |
|---|---|---|---|---|
| Hand-written specs and proofs | ~190 lines (232 with comments) | ~45 lines of annotations | ~130 lines of annotations, including arithmetic lemmas | ~390 lines (no comments or blanks; with `InsertAt`), ~140 more for `SortedSet`; contract tests ~90 |
| Proof effort | many iterations: tactics, list lemmas, quirks of the library's models (`deref`, `Vec::set`) | passed on the first run, after one syntax fix | many iterations, mostly working around the tool | 39 build rounds, with `SortedSet`: tactics, and word arithmetic with `word` and `omega` |
| CI time | ~2.5 min (proofs ~3 s with Mathlib cached) | ~20 s (~1 s locally) | ~70 s; ~3 min with the spec checks | ~13 min to build Perennial when not cached (57 CPU-minutes); then ~55 s for all the proofs (`go/intervalset` 33 s) |
| The 4 original bugs | found, as unprovable Lean goals | found, at the Rust line | found, at the Go line | 3 of 4, as unprovable goals: `hi - lo + 1` at `MaxUint32` makes `Isqrt` hang, and a hang is outside a partial-correctness triple (below) |
| PR #1 (passed every test) | found | found | found (by the spec tests) | found: at the early return, nothing shows that everything before `mid` is `< x` |
| Concurrency | not supported | lock invariant (`RwLock`); the race is rejected. Lock-free: proved, in a transcription; memory orderings out of reach | lock invariant (`sync.Mutex`); the race is rejected | lock invariant (`sync.Mutex`); the race is rejected |
| Trusted | Lean kernel, plus the Rust → Lean translation and Aeneas's models of `std` | Verus, Z3, `vstd`'s specs of `std` | Gobra, Viper, Z3 / Boogie, Gobra's stubs of `std` | Lean kernel, goose's translation, Perennial's semantics of Go; `sync.Mutex`'s spec is proved against goose's translation of Go's own `sync`, down to models of `sync/atomic` and the runtime's semaphores |
| Messages point at | Lean goals about the generated code | lines of the Rust source | lines of the Go source | Lean goals about the generated code |
| Problems with the tool | setup (OCaml, nightly Rust, matching versions), solved by the prebuilt releases | one breaking syntax change (`final(v)` for `&mut` results) | 8+: crashes, a solver regression, a flaky proof, a docs mismatch | 4, each worked around in the proof (below) |

**On the shipped file** (task T72gpj). The Verus proofs of the three
functions were first about a copy, `verus/lib.rs`, that nothing compared
with `src/lib.rs`, and it had drifted: its `insert_sorted` wrote
`v.set(i, prev)` and `lower_bound(v.as_slice(), x)` where the shipped one
writes `v[i] = v[i - 1]` and `lower_bound(v, x)`. The specs, invariants
and proof hints now sit on `src/lib.rs` inside `verus! { ... }`, as on
`src/interval_set.rs`, and the copy is gone. Verus took the shipped code
as written, at the first run, with the same 100 obligations as the file
and its copy together. The Lean extraction changed only in its source
positions, and the proofs built unchanged. The spec checks and the
threaded sample, which are Verus only, moved to `src/spec_checks.rs` and
`src/concurrent.rs`, behind `#[cfg(verus_keep_ghost)]`.

## A type with invariants: `IntervalSet`

`src/interval_set.rs` keeps a set of values of any `T: Ord + Copy` as
half-open ranges, with three invariants: every range is non-empty, the ranges are sorted, and they
neither overlap nor touch. `contains` is a binary search; `insert_range`
merges the new range with every range it overlaps or touches;
`remove_range`, added later to measure the cost of a change (below), cuts
`[a, b)` out and can split a range in two. The proofs show that all three
keep the invariants, that `contains(x)` is exactly membership, that
`insert_range(a, b)` adds exactly `[a, b)` and `remove_range(a, b)` removes
exactly `[a, b)`, and that nothing panics or overflows.

| | Aeneas + Lean | Verus | Gobra | Goose + Perennial |
|---|---|---|---|---|
| Result | proved | proved | **not verified** | proved, `RemoveRange` included (ported to Go to measure the change, below) |
| Hand-written lines, before `remove_range` (no comments or blanks; the Rust is 71) | ~400 of proof (~690 with it) | ~105 of contracts and invariants on the code, ~300 of lemmas (~450 with it), ~130 of order laws | — | ~600 of proof (the Go is 59 lines), ~175 of them the pure merge theorem |
| Generic over `T` | any `LinearOrder` the `Ord` instance computes; proved for `u32` | any `T` with vstd's `obeys_cmp::<T>()`, which vstd proves for integers | no (`uint32`) | no (`uint32`) |
| Check time | a few seconds | ~1 s | 6–10 min per function, unfinished | ~30 s |
| Planted bug (a range touching on the right is not merged; the hand-written test passes) | found: one unprovable goal | found: one failed lemma precondition | — | found: one unprovable goal, where the merge loop's exit must give `b < rs[j].Lo` |
| Hard part | index arithmetic on the rebuilt list | Z3's resource limit: one big function had to be split into helpers, and `mem` made opaque | the tool (below) | the heap proof's bookkeeping: three loops, each with its own invariant over the slices |

- **Verus lost its lead.** On the three functions it needed a quarter of
  Lean's proof text; here it needs about as much (~400 lines against
  ~400, plus ~130 for the order laws). Invariants over sequences and "for every `x`" specs need
  explicit witnesses (`choose`), triggers and case splits, which is the
  same work Lean asks for, written in a different syntax.
- **Verus specs and proofs can be kept apart.** `src/interval_set.rs`
  holds the code, its contracts and loop invariants, with each proof step
  a one-line lemma call; the lemmas live in `src/interval_set/proofs.rs`.
  The contracts themselves have to stay on the functions.
- **One source serves cargo, Verus and Aeneas.** `src/interval_set.rs` is
  the Verus-annotated file itself, not a copy. In a normal build the
  `verus!` macro erases specs, proofs and ghost code, so `cargo` and
  Charon see plain Rust, and the Lean proof is about the same code Verus
  checks. The costs: a `vstd` dependency, `#[cfg(verus_keep_ghost)]` on
  the imports and modules only the proofs use, `&self.ranges` instead of
  `as_slice()` (Aeneas has no model of it), and the code takes the shape
  Verus wants (`insert_range` split into `merge_from` and `splice`). Lean
  did not mind the split: its proof was ported in two compile rounds, all
  lemmas reused, at about the same length (~400 lines).
- **Generic code costs little in Lean, more in Verus.** The code only
  compares bounds, so the proofs carry over to any total order. In Lean,
  Mathlib supplies the order theory: the facts `omega` proved on integers
  go to the `order` tactic, and one lemma from Mathlib (two overlapping
  intervals unite into one) replaced a page of case analysis. In Verus,
  vstd's `obeys_cmp` only states the laws of `partial_cmp`: the usable
  facts (`<` transitive, `<` with `<=`) had to be proved first, as
  broadcast lemmas Z3 applies by itself. After that, the proofs went
  through with few changes in both tools.
- **Gobra failed on it.** On a slice of structs, a quantifier with the
  natural trigger `{ rs[k] }` is silently unusable: even an empty function
  cannot pass a precondition on to the identical postcondition. With the
  trigger `{ &rs[k] }` that works, but then checking the 15-line binary
  search took 6 minutes, with 3 "unexpected Viper error" crashes, and the
  whole file did not finish in 10 minutes. Its spec would also have been
  weaker: Gobra could not use "for every `x`, `x` is in the result iff …"
  in a contract. The attempt is in `go/intervalset/` and is not part of
  `make gobra`.
- **Goose and Perennial verified it**, with the specs of Lean and Verus:
  `Contains(x)` is exactly membership, and `InsertRange` keeps the
  invariants and adds exactly `[a, b)` (see
  [Goose and Perennial](#goose-and-perennial-a-second-verifier-for-go)).

### Changing the code: `remove_range`

How do the proofs hold up when the code changes? `remove_range(a, b)` was
added to the one annotated source, and both proofs were brought back to
green. The change was done the way it would be without proofs: the
existing helper `splice`, which put one merged range in place of
`s[i..j]`, was generalized to put in a slice of 0, 1 or 2 ranges, and
`insert_range` now passes it one. `remove_range` reuses the binary search,
adds a linear scan for the end (`first_starting_from`) and a helper that
cuts `[a, b)` out of the first and last range met (`trim`). The
TypeScript got the same change later (task T4pdmf), with LemmaScript's
Lean and Dafny proofs.

| | Aeneas + Lean | Verus | Goose + Perennial (Go) | LemmaScript (Lean / Dafny, TypeScript) |
|---|---|---|---|---|
| Existing proofs that broke | the last copy loop of `splice` (renamed, below) and the spec of `splice`; the list lemmas `getElem!_splice`, `length_splice`, `Valid.splice`, `Mem.splice`; `insert_range.spec` (a few lines) | `spliced`, `lemma_splice` (for `insert_range`), `lemma_spliced_index`, `lemma_splice_valid`, `lemma_splice_mem`; and the buggy copy in `verus/demo_interval_set.rs`, which shares the lemmas, had to take the new `splice` | the tail of `InsertRange`'s proof after its merge loop (its two copy loops, now in `splice`); the planted `InsertRange` of the demo, regenerated from the new proof | with a shared `splice`: `insertRange` in Lean, which then knew nothing of `splice`'s result; in Dafny, `lsc regen` could not merge the changed `return`, twice |
| Repair | ~175 lines rewritten, 2 build rounds | ~130 lines rewritten, 2 runs: one resource-limit timeout, fixed by a case split | ~230 lines (`splice`'s three copy loops, and its call) for the 133 they replace, 4 build rounds | none once `splice` was undone; two merge conflicts resolved by hand |
| New proof for `remove_range` | ~240 lines, ~14 build rounds | ~140 lines of lemmas plus contracts and invariants on 3 functions, 3 runs: a misnamed spec, one missing `use_type_invariant` | ~415 lines: ~210 for the pure theorem (`remove_correct`), ~205 for the heap proofs of `firstStartingFrom`, `trim` and `RemoveRange`; 4 build rounds | Lean: ~170 lines (~90 of lemmas, ~80 of proof), ~9 rounds. Dafny: ~70 lines in `removeRange`'s body, 2 runs |
| Agent time (wall clock) | ~4 min repair, ~9 min new | ~4 min in all | ~13 min in all, the Go change and its test included | ~16 min in all, the TypeScript, both proofs, the tests and the tla-ts model |
| Code changed for the tool | `trim` became its own function (below) | none | none: `splice` and `trim` follow the Rust | `splice` not shared; `trim` states its own result (below) |

- **A change to a shared helper costs a re-proof of the helper, not of its
  callers.** Generalizing `splice` broke `insert_range`'s proof in both
  tools, but only where it used `splice`'s spec: everything about the
  merge loop stood. In both, the generalized lemmas took the old proof's
  structure with one more case (the seam between `mid` and what follows).
- **Aeneas names loops by position.** Adding the copy loop for `mid` in the
  middle of `splice` made the old second loop `splice_loop2`, and the
  name `splice_loop1` now meant the new loop. The old Lean theorem for
  `splice_loop1` then failed against different code, not with a missing
  name. A diff of `Funs.lean` shows it; nothing else warns.
- **Verus took the change in stride; Lean needed many more rounds.** The
  Verus lemmas mirror the Lean ones closely, and Z3 fills in the index
  arithmetic and the case analysis of what is left of a range. In Lean
  each such case is written out: which part of a 2-range list an index
  falls in, how `getElem!` of a list literal unfolds (`simp` rewrites it
  into a form `order` no longer matches), and `tauto` timing out on the
  final propositional step.
- **Lean shaped the code once more.** Computed inline in `remove_range`,
  the leftover ranges come out of two nested `if`s, and Aeneas's `step*`
  then splits the rest of the function, the `splice` call included, into
  four copies. Moved into `trim`, they get a spec of their own, and
  `remove_range`'s proof is a straight line of `step`s. Verus did not need
  it, but it reads better.
- **In Perennial the change cost the same kind of work, in more lines.**
  `splice` took `InsertRange`'s copy loops as they were, plus a third for
  `mid`; the merge loop and its pure theorem stood. The pure theorem of
  `RemoveRange` went through on its first build: written with `Valid` and
  `Mem` of appended lists (`take i ++ pieces ++ drop j`) rather than with
  indices, it needs no index arithmetic. The heap proofs took three
  rounds, for Perennial's specs of `append` and slice literals, and for
  the `nil` slice that `var mid []Range` starts as.
- **In LemmaScript a helper is known only by its contract.** Called from a
  method, even a pure helper is a method call, and the caller gets its
  `ensures`, not its body. The shared `splice`, a one-line spread with no
  contract, left `insertRange`'s Lean proof knowing nothing of its result.
  So `splice` was undone: each function writes its own spread, which
  `lsc` translates inline. `trim` got the contract
  `\result === trim(s, i, j, a, b)`, which names its own pure mirror and
  lets the Lean proof unfold it. In Dafny, where a pure helper is a
  `function` and its body is visible, `splice` had been fine.
- **The Lean proof is two general lemmas and a straight line.** One gives
  the index form of `s[..i] ++ mid ++ s[j..]` for any `mid`; one says what
  `trim` keeps, by cases on its two `if`s. `removeRange`'s proof then
  splits only on where an index falls. As in the Aeneas proof, `omega`
  needed care: it failed with an internal type error until the long
  `Pure.trim …` term was generalized to a variable and unrelated
  hypotheses were cleared.
- **Dafny again cost less.** The same case analysis, written as
  `assert`s on which piece an index falls in, verified on the second run,
  and its new lines are about half Lean's. `lsc regen`, which keeps the
  hand-written lines through a regeneration, refused a changed generated
  line next to them: both conflicts (the old `return` in `insertRange`
  and in `removeRange`) needed a hand merge.
- **The time is an agent's, not a person's.** Both proofs were written by
  the same agent that wrote the code, in one sitting, with the existing
  `insert_range` proofs as a pattern. A person new to either tool would
  take far longer; the ratio between the two is the useful number.

### A proved model instead of proved code

The approach of AWS Cedar: prove a model, not the code, and test the code
against the model. `model/Model/IntervalSet.lean` is an executable model
of `IntervalSet`, written to be read: plain recursion over a list of
pairs, with no binary search and no splice. Its proofs are the same
properties as the Aeneas proof: insert and remove keep the invariants,
insert adds exactly `[a, b)`, remove takes exactly `[a, b)` away. One more
says that each set has exactly one valid list of ranges (`Valid.ext`).
Lean compiles the model into a program, and `pbt/differential.rs` runs it
and the Rust code on the same random operations, comparing the result of
each one (`make differential`, `make differential-demo`).

| | Aeneas + Lean (proved code) | Lean model + differential testing |
|---|---|---|
| Hand-written lines (no comments or blanks) | ~400 of proof, plus the order theory from Mathlib | 24 of model, ~230 of proof; ~170 of harness (Lean I/O, Rust) |
| Effort | many rounds; index arithmetic on the rebuilt list | 3 build rounds of ~2 s each: `omega` and induction on the list, no index arithmetic |
| Dependencies | Aeneas, Charon, Mathlib | core Lean only |
| Generic over `T` | yes | no: `Nat` (the code only compares, so `u32` behaves the same) |
| What is guaranteed about the Rust code | every input | the inputs the generator makes |
| Panics, overflow | proved absent | only those the generator reaches |

On the planted bug of `demo/` (a range touching on the right is not
merged), 20 runs of up to 10 000 cases each:

| Comparing | plain generator (uniform `u32`) | informed generator (values below 32) |
|---|---|---|
| the ranges after each operation | missed | found in 20 of 20, median 28 cases: `[Insert(15, 16), Insert(0, 15)]` gives `0-15 15-16`, the model `0-16` |
| only the answers of `contains` | missed | found in 20 of 20, median **1 122** cases |

- **The model is the cheap half.** The model and its proofs took
  ~250 lines and three build rounds, against ~400 lines and many rounds
  for the code. A list of pairs, taken apart by recursion, needs no
  indices, so `omega` closes almost every step. The Rust code's binary
  search and in-place splice are what make its proof long.
- **Differential testing finds what PBT with the same generator finds,
  no more.** The proptest property of the PBT section, which checks the
  invariants directly, finds the same bug in ~22 cases, and both miss it
  with the uniform generator. The model's proofs say the model is right.
  They say nothing about which inputs the test makes, so the generator
  problem of PBT is still there.
- **What the model adds is an oracle you can trust and read.** The
  property in `pbt/properties.rs` is a restated spec, checked by nothing.
  The model is proved, and short enough to review as the spec.
- **Compare the representation, not only the answers.** Comparing only
  `contains`, the bug shows once a probe lands on the boundary value:
  40 times more cases. `Valid.ext` is what makes comparing the ranges
  sound: two valid lists with the same values are equal, so any
  difference in the ranges is a bug in the Rust code.
- **The tie between model and code is the weak link, as in Cedar.** The
  model can be right while the code differs from it on inputs the
  generator never makes: anything near `u32::MAX` with the informed
  generator, any touching ranges with the uniform one. An Aeneas proof
  has no such gap. It also proves that nothing panics, which the model
  cannot say about the Rust code.

## Nonlinear arithmetic: Barrett reduction

`src/barrett.rs` reduces `x: u32` modulo `q` without dividing: `new(q)`
stores `m = ⌊2³²/q⌋`, and `reduce(x)` estimates the quotient as
`⌊x·m / 2³²⌋` (a 64-bit multiply and a shift), subtracts, and corrects at
most once. `q` is a run-time value, so the proof is about products of
unknowns: nonlinear arithmetic, which SMT solvers are bad at. The spec is
`reduce(x) == x % q` for every `x` and every `q > 1`, with no overflow.
Like `IntervalSet`, one annotated file serves cargo, Verus and Aeneas.

| | Aeneas + Lean | Verus |
|---|---|---|
| Result | proved | proved |
| Proof (no comments or blanks; the Rust is ~15) | ~75 lines | ~55 lines: a 29-line lemma, ~16 lines of steps in `reduce`, the invariant |
| Iterations | ~6 builds | 3 runs |
| Check time | ~1 s | ~1 s |
| Planted bug (`m` rounded up: `x - quot·q` underflows, first at `x = 2 173 836` for `q = 3329`) | found: `nlinarith` fails on "the estimate is never too big" | found: the same step, a failed `nonlinear_arith` assertion |

- **Unaided, Z3 proves nothing here.** With no hints Verus reports the
  overflow of `x·m` and the underflow of `x - quot·q`. Each nonlinear step
  has to be written as its own `assert(…) by (nonlinear_arith)`, and given
  exactly the facts it needs in `requires`: even `(quot + 1)·q = quot·q + q`
  had to be stated.
- **In Lean, `nlinarith` takes bigger steps,** once handed the right
  products (`x·(m·q + q)`, `x·q < 2³²·q`). The machine-integer side (casts,
  the shift as a division) was routine with Aeneas's lemmas.
- **The expected gap did not show.** Barrett's bound is an inequality
  argument, not number theory, so Mathlib had little to add: both tools
  needed the same human insight (`m·q ≤ 2³² < m·q + q`, then multiply
  through) and similar effort. Modular inverses and wrapping
  multiplication (Montgomery reduction) would test the number-theory side.
- **Both "found" the bug the same way:** the failing step is the one that
  is false. As always with a failed `nlinarith` or `nonlinear_arith`, the
  failure alone does not say "false" rather than "too hard"; the
  counterexample (`demo/examples/counterexamples.rs`) does.

## Modular arithmetic: Montgomery reduction

`src/montgomery.rs` is the number-theory counterpart. `new(q)`, for odd
`q < 2³¹`, computes `q' = -q⁻¹ mod 2³²` with four Newton steps on wrapping
`u32` arithmetic. `reduce(t)`, for `t < q·2³²`, sets `m = t·q' mod 2³²`, so
that `t + m·q` is a multiple of `2³²`, shifts, and subtracts `q` at most
once. Spec: `r < q` and `r·2³² ≡ t (mod q)`. The proof needs a modular
inverse, divisibility by a power of two, and wrapping multiplication.

| | Aeneas + Lean | Verus |
|---|---|---|
| Result | proved | proved |
| Proof and specs (no comments or blanks; the Rust is ~20) | ~85 lines | ~140 lines: ~80 of lemmas, ~60 of contracts and proof steps |
| Iterations | ~9 builds, mostly lemma names and casts | ~10 runs, two of them dead ends |
| Check time | ~2 s | ~1.5 s |
| Planted bug (three Newton steps: right for the NTT primes the test uses, wrong for `q = 3`) | found: `linear_combination` fails | found: the `bit_vector` assertion that `q·x₃ ≡ 1 (mod 2³²)` fails |

- **Here Lean was clearly ahead.** In `ZMod (2^32)` wrapping arithmetic is
  ring arithmetic, so the Newton iteration is a ring identity
  (`1 - q·x₄ = (1 - q²)^16`, closed by `linear_combination`) plus one fact
  from number theory: `8` divides `1 - q²` for odd `q`, so `2³²` divides
  its 16th power. Divisibility in `reduce` is one more `linear_combination`.
  Aeneas proved both 64-bit overflow checks by itself.
- **Verus needed three kinds of workaround.** Bit-blasting the whole
  Newton chain, or the 64-bit product in `reduce`, exceeds Z3's resource
  limit. One `bit_vector` lemma per Newton step does work. vstd specifies
  `wrapping_mul` with `%` and `wrapping_sub` with a case split, which Z3 did
  not relate to the truncating casts of those lemmas: two more `bit_vector`
  lemmas bridge them. Divisibility had to be done on integers, as a chain
  of eight `div_mod` lemma calls (each `x mod R` rewrite by hand).
- **The two tools work at different levels.** Lean reasons in the right
  algebra (`ZMod`) and lets `ring` do the bookkeeping. Verus reasons about
  bits and integers, and the human has to find the slices Z3 can handle.
  Barrett did not show this, because its proof is about inequalities, not
  congruences.

### The same two reducers in Go, with Gobra

`go/arith` ports Barrett and Montgomery to Go (task Tgyg0j), with the
specs of `verus/`, and Gobra proves them with `--overflow`, so every
machine-integer operation is checked too. `go/demo/arith.go` has the two
planted bugs.

| | Barrett | Montgomery |
|---|---|---|
| Result | proved | proved |
| Proof and specs (no comments or blanks; the Go is ~20 and ~35) | ~135 lines | ~180 lines |
| Iterations | many runs: two whole-package runs stopped after 10 and 14 minutes, then one function at a time | ~4 runs |
| Check time | 20 s for the package (both files); ~10–30 s for one function | |
| Planted bug | found: `NewBarrett`'s postcondition (the invariant `m·q ≤ 2³²`) fails, in 9 s with Z3 4.16.0; with Z3 5.5.0, in about two runs in three, a timeout instead (below) | found only with a time limit: Z3 does not refute the goal, and Gobra runs forever; with Z3 5.5.0 on GitHub's runners, at times, an error in `NewMontgomery` instead (below) |

- **The proof follows Verus's, with less help from the tool.** Every congruence is a written-out multiplier (`q·x = 1 + a·M`),
  as in the Dafny proof of the TypeScript port, and every nonlinear step is
  its own lemma: there is no `nonlinear_arith`, no `bit_vector`, no
  modular-arithmetic library. The arithmetic lemmas (`LemmaDivMod`,
  `LemmaUnique`, `LemmaMulLe`) are written from scratch.
- **The cost is in failure, not success.** Carbon, the backend `make gobra`
  uses, sets no time limit, so a goal Z3 cannot settle spins for as long as
  one lets it. Run on the whole package, a hard or false goal looks the
  same as a slow one. Splitting each lemma into one or two nonlinear steps
  made each pass in seconds; finding which one spun meant verifying one
  function at a time (`-i file@line`).
- **A false goal looks like a hard one.** The one wrong constant in the
  Montgomery proof (a multiplier of 8 where 1 was right, so a precondition
  was false) showed up as a timeout, not as an error. The three-step Montgomery of the demo does too: the
  proof that `q·qinv ≡ -1 (mod 2³²)` is false, and Z3 searches for ever.
  `make gobra` and `make gobra-demo-check` give Boogie a limit per goal
  (`scripts/boogie-time-limit.sh`); Gobra then reports "timed out", as an
  internal error that names the function but no line. Verus has a
  resource limit and reports a failed assertion at its line.
- **A correct proof's time is heavy-tailed, so a limit needs retries.**
  `go/sorted`, run as `make gobra` runs it (8 goals at a time), verified in
  4–8 s in most runs, but in 2 of 10 one goal took 243 s, or ran into a
  600 s limit; a fresh Z3 per goal (`/restartProver`) did not change that.
  `go/arith` never took over 11 s. A fixed limit would fail correct proofs
  at random. So `make gobra` gives each goal 120 s and reruns a run that
  timed out with another Z3 seed, up to 3 times; a goal that cannot be
  proved times out on every try. The demo, whose three-step Montgomery
  usually times out, gets one 60 s try, and `make gobra-demo-check` two
  attempts: a goal that should fail at once also, rarely, times out.
- **Z3 crashes, so Gobra now runs with Z3 5.5.0.** On GitHub's runners
  the Z3 4.16.0 of the Gobra image segfaulted on the demo's Montgomery goal
  in 3 of 33 runs (PR #29), and Boogie reported the goal "inconclusive", so
  `make gobra-demo-check` failed (PR #27). The goal Gobra emits differs a
  little from run to run; one of ten captured here crashes Z3 4.16.0 every
  time, on arm64 too. A debug build puts the crash in the nonlinear
  solver's levelwise projection: it sorts algebraic numbers with
  `std::sort`, whose comparator refines the numbers as it compares them,
  and its unguarded insertion pass reads past the start of the array (Z3
  issue #9991, fixed in 5.0.0 by PR #10001). Turning the projection off
  (`nlsat.lws=false`) ends the crash but slows correct proofs past the
  limit (`LemmaNewtonAlgebra` timed out on three seeds). `make gobra` mounts
  the Z3 of `go/z3-version` over the image's (`scripts/z3-setup.sh`).
- **Z3 5.5.0 needed one proof reworked.** `Montgomery.Reduce` proved in 2
  of 12 trials (3 captured goals × 4 seeds, 60 s each); the rest ran out
  the limit. Its branches returned `u` and `u - q` after lemmas about
  `(u·R) mod q` and `((u - q)·R) mod q`, while the postcondition is about
  `(r·R) mod q`: equal terms only through the linear equation `r = u - q`,
  an equality Z3 4.16.0 propagated and 5.5.0 mostly does not. Bisecting
  with `assume false` misled: the goal's text changes from run to run, so
  one run says little. Now `Reduce` sets `r` in both branches and calls one
  lemma, `LemmaReduceResult`, whose postcondition is about `r` itself:
  12 of 12 trials, 0.2 s on average. Keeping the Go as it was, with the
  lemma about a ghost copy of `u - m.q`, gave 4 and 5 of 12: the proof
  needed the code's own variable. The goose translation changed with the
  code, and Perennial's proof of `Reduce` went through unchanged. Turning off Z3's nonlinear engines one
  at a time instead (Gröbner, Horner, NRA, order, tangents) left it at 1 to
  4 of 12. The rest of `go/sorted` and `go/arith` proves in ~50 s, as
  with 4.16.0, with no retries in three runs.
- **With Z3 5.5.0 the demo's Barrett bug is usually a timeout.** Boogie,
  after the first failing assertion, asks Z3 again for the others. On
  `NewBarrett`'s false goal Z3 5.5.0 neither refutes it nor gives up
  ("incomplete quantifiers", which Boogie reports as the error) within
  60 s in 8 to 9 of 12 trials; 4.16.0 gave up in under a second in 3 of 4.
  Stating `m·q` as `a - a mod q` did not change that. So
  `make gobra-demo-check` takes either the error at its line or a timeout
  of `NewBarrett`. `NewMontgomery` went the other way: on the first CI run
  after the merge (January 2027), Z3 5.5.0 ended its goal within 60 s, in
  both attempts, and Boogie reported an error in the function where the
  check wanted a timeout; here on arm64 it has always timed out. So for
  both functions the check (`scripts/gobra-demo-check.sh`) takes one
  finding, an error inside the function or a timeout of it, and fails on
  any other error or timeout, or on a second finding in either function.
- **One lemma was most of the tail.** `go/sorted`'s division lemma
  (`LemmaDiv`, `q·m ≤ n < q·m + m`) took 37 s, 63 s or under 1 s, by Z3
  seed, and over 15 minutes in one parallel run. Stated with the
  remainder's bounds first, as `LemmaDivMod` in `go/arith` is, it takes
  under 1 s.
- **Gobra v26.09's gaps, each worked around where it applies:** it cannot
  parse digit separators (`0x1_0000_0000`); it does not relate `>>` to
  division, so shifts are written as divisions; and it knows neither bound
  of an unsigned value (gobra#192), so contracts state `0 <= x && x <=
  4294967295`. Wrapping `uint32` multiplication is written as a `uint64`
  product reduced mod 2³²: Gobra's `--overflow` rejects the wrapping
  operation itself.

### And with Goose and Perennial

`perennial/FvEval/Proof/Arith.lean` proves the same Go code, with the
specs of Gobra's contracts, in core Lean: Perennial's project has no
Mathlib, so there is no `ZMod`, `ring`, `nlinarith` or
`linear_combination`.

| | Barrett | Montgomery |
|---|---|---|
| Result | proved | proved |
| Proof and specs (no comments or blanks) | ~115 lines | ~225 lines |
| Iterations | 9 builds of the file, and 6 checks of single lemmas, for both | |
| Check time | ~5 s for both | |
| Planted bug | found: `NewBarrett`'s invariant `m·q ≤ 2³²`, where only `m·q ≤ 2³² + q - 1` holds | found, at once: the last step needs `2³² ∣ q·x₃ - 1`, and three steps give `2²⁴` |

- **`grind` stands in for `ring`.** The Newton step is one lemma about
  integers: if `N ∣ q·x - 1` and `y ≡ x·(2 - q·x)` modulo `2³²`, then
  `M ∣ q·y - 1` for any `M` dividing both `2³²` and `N²`. Applied four
  times, from `8 ∣ q² - 1`, it gives `2⁶`, `2¹²`, `2²⁴`, then `2³²`.
  Divisibility is an explicit witness, with `grind` checking the ring
  identity behind it; congruences modulo `2³²` come from `omega`, which
  knows `%` by a constant.
- **The inequalities are written out, as in Gobra.** Barrett's bounds are
  the products of Gobra's lemmas (`d·q·2³² ≤ x·m·q ≤ x·2³²`), each made
  with `Nat.mul_le_mul` and closed by `grind`.
- **Word arithmetic is the rough edge.** Perennial's `word` tactic does not
  know the value of a product or a quotient of words (`toNat` of `*` or
  `/`); `BitVec.toNat_mul` and `BitVec.toNat_udiv` do. `bv_decide` would
  bit-blast them, but it rests on `Lean.ofReduceBool`, an axiom beyond the
  standard three, so it was not used.
- **A false goal fails at once.** The three-step Montgomery fails with a
  type mismatch (`16777216 ∣ …` for `4294967296 ∣ …`), where Gobra's Z3
  searched until a time limit.

## Ownership: a binary search tree

`src/bst.rs` is a binary search tree of `u32` keys in
`Option<Box<Node>>`. Spec: the tree stays a BST, `insert` adds exactly the
new key and returns whether it was new, and `contains` is membership. The
point is ownership: `insert` writes through a `&mut` into the middle of the
tree.

| | Aeneas + Lean | Verus |
|---|---|---|
| Result | proved | proved: the recursion; the loop as written only with loop isolation turned off |
| Proof and specs (no comments or blanks; the Rust is ~60) | ~115 lines | ~60 lines |
| Iterations | ~9 builds, mostly tactic syntax | ~12 runs on the loop (stuck at the early `return`), then the recursion passed on the first run; the loop passed later, after a maintainer's hint |
| Check time | ~1 s | ~1 s |
| Planted bug (no case for a key already there: a duplicate goes right) | found: `scalar_tac` fails on `k < key` | found: the assertion `k < key` fails |

- **Aeneas took the idiomatic code as is.** The `insert` everyone writes
  is a loop: `while let Some(node) = cur { cur = &mut node.left … }`, with
  an early `return false` on a duplicate and `*cur = Some(…)` at the end.
  Aeneas translated it, with no rewrite, into a recursive Lean function
  that returns the rebuilt subtree: the `&mut` becomes a value passed down
  and a value passed back. The proofs are then plain inductions on the
  tree, with no notion of borrows left.
- **Verus could not prove that loop.** Verus reasons about a `&mut` with
  prophecies: `final(cur)` is the value `*cur` will have when the borrow
  ends. In the loop, `cur` borrows from `self`, so no loop invariant can
  name `final(self)` (rustc's borrow checker rejects the spec), nor `*cur`
  once `node` borrows from it. Ghost copies taken before the loop and
  updated in the body get around both, and the body verifies. But at the
  early `return`, inside the loop, Verus loses the link between the copy of
  `final(self)` and `final(self)` itself, and the postcondition fails,
  although every fact about the copy is proved. The same happens in a
  four-line function with no tree
  ([verus#3731](https://github.com/verus-lang/verus/issues/3731)). We
  reported it as a bug; a maintainer explained it as loop isolation: Verus
  checks a loop body knowing of what came before the loop only what the
  invariant says, and the link from the copy to `final(self)` is a fact
  from before the loop that no invariant can restate, since `final(self)`
  cannot be named while `cur` borrows from it. That last part is the bug,
  fixed in [verus#3732](https://github.com/verus-lang/verus/pull/3732).
  Meanwhile `#[verifier::loop_isolation(false)]` keeps the facts from
  before the loop in view, and with it the loop as written verifies
  (`verus/bst_loop.rs`, ~70 lines for `insert`, same invariants; without
  the attribute, the same file fails at the `return`). Leaving the loop by
  `break` and returning after it also verifies. A plain `break`
  with a flag is rejected by rustc's borrow checker (`node` still borrows
  `cur` on that path), but a loop that stops *at* the key, by testing it
  through a shared borrow before taking `&mut node.left`, and checks
  `cur.is_some()` after the loop, verifies with the same invariants
  (~95 lines for `insert`, against ~45 for the recursion). The recursive
  version, with `old(cur)` and `final(cur)` in its contract, passed on the
  first run, and is what `src/bst.rs` keeps: the Lean proof is about it.
- **Text and effort.** Verus needed about half of Lean's proof text: Z3
  unfolds the recursive spec functions and does the set reasoning, where
  Lean spells out each branch (`Set` extensionality, `omega` on the order
  facts). Lean's proof could likely be shorter with more automation.
- **Where each one stands.** The Aeneas approach is strongest when the
  code is what Rust programmers write: the translation is a functional
  program, so how the borrows are arranged does not matter for the proof.
  Verus's prophecies are the more direct model of `&mut`, and they work
  well across calls. Inside loops, where a cursor borrows from the
  parameter, they need a non-default setting (loop isolation off) and
  knowing to reach for it: the error at the `return` does not point there.

## Idiomatic Rust: what each tool accepts

`idioms/` has twelve small functions written the way Rust is usually
written, each with a spec. Verus checks them where they are
(`idioms/src/as_written.rs`); Lean proves what Aeneas extracts
(`lean/Idioms/Spec.lean`). Where a tool could not verify the code as
written, the loop version it needed is in `idioms/src/rewritten.rs`, and
was proved instead.

| Idiom | Aeneas + Lean | Verus |
|---|---|---|
| `a.iter().map(\|&x\| x as u64).sum()` | rewrite: no model of `Map` or `Sum` | as written: `ensures` on the closure, ~25 lines of proof |
| `for &x in a { … }` | as written | as written: a loop invariant |
| `for i in 0..n { … }` | as written | as written: a loop invariant |
| `.filter(…).count()` | rewrite: no model of `Filter` or `count` | rewrite: accepted, but vstd's `count` does not say it runs the predicate on every element, so the exact count cannot be proved ([verus#3730](https://github.com/verus-lang/verus/issues/3730)) |
| `.position(…)` | rewrite: no model | as written: `ensures` on the closure |
| `.copied().max()` | rewrite: Aeneas crashes on `copied` ([aeneas#1435](https://github.com/AeneasVerif/aeneas/issues/1435), [#1164](https://github.com/AeneasVerif/aeneas/issues/1164)) | rewrite: rejected, no spec for `copied` and `max` |
| `.map(…).collect::<Vec<_>>()` | rewrite: no model of `Map` | as written: `ensures` on the closure |
| `a.checked_add(b)?.checked_mul(2)` | rewrite to `match`: no model of `?` on `Option` | as written, nothing to add |
| `x.map(…).unwrap_or(0)` | as written | as written: `ensures` on the closure |
| `v.retain(…)` | rewrite: no model | rewrite: rejected, no spec |
| `v.sort_by_key(…)` | not done: needs a hand-written sort and a permutation proof | as written: ~10 lines of proof |
| a trait and a generic `fn bigger<T: Area>` | as written | as written |
| **As written** | **4 of 12** | **9 of 12** |

- **Verus accepts much more idiomatic Rust.** vstd specifies most iterator
  adapters (`map`, `filter`, `position`, `sum`, `collect`), `Option`'s
  combinators, `?`, and `sort_by_key`. What it needs in return is
  annotations: an `ensures` on each closure, and sometimes a name for an
  intermediate iterator so that a proof can refer to it. The specs are
  "prophetic": a mapped item is only known to be `f(x)` once it has been
  produced. So `sum` needs a proof that every prefix fits in a `u64`
  (~25 lines), but `position` and `collect` needed nothing more.
- **Aeneas translates `for` loops, `Option::map`, traits and generics,
  and little of `Iterator` beyond `next`.** Eleven of the twelve went
  through Charon and Aeneas, but seven call `std` functions Aeneas has no
  model for. Those come out as axioms to write by hand (and trust), so six
  were rewritten as loops instead and `sort_by_key` was left out.
  `.copied().max()` crashed Aeneas, and so does the whole crate (at the
  `Iterator` trait): a method bound like `where Self: Iterator<Item = &'a T>`,
  as on `copied` and `cloned`, fails a check in Aeneas (aeneas#1164), so `idioms/charon.args` makes Charon start from only
  the items Lean proves.
- **A rewrite costs little code and a lot of proof.** Each rewrite is
  three to six lines of plain Rust. Its Lean proof is a loop invariant
  over the slice iterator, 30–55 lines per loop. The three Verus rewrites
  needed 10–25 lines of invariant and hints each.
- **Neither tool has everything.** vstd specifies `sort_by_key` and
  `collect` but not `Vec::retain` or `Iterator::max`; Aeneas has neither.
  vstd's spec of `count` is too weak for the obvious use. Both libraries
  grow with each release, so the tally will change.
- **Totals.** Lean: ~375 lines of proof for ten functions (four as written,
  six rewrites), ~2 s. Verus: ~170 lines of specs and proofs for twelve
  functions (nine as written, three rewrites), ~4 s.

## Concurrency without a lock: an SPSC ring buffer

`spsc/` is a single-producer, single-consumer ring buffer on atomics: the
producer publishes `tail` with a `Release` store after writing a slot,
the consumer reads it with an `Acquire` load before reading the slot, and
the same the other way for `head`. Two variants have a planted bug:
- **`EarlyTail`**: the producer stores `tail` before writing the slot, so
  the consumer can read it before the value is there. A protocol bug:
  sequential tests cannot see it, since `push` returns before the next
  `pop`.
- **`RelaxedTail`**: the producer stores `tail` with `Relaxed`, so the
  consumer can see the new `tail` before the value. A memory-ordering bug.

| | Aeneas + Lean | Verus | loom | Stress test (x86-64) | Sequential tests |
|---|---|---|---|---|---|
| What is checked | `spsc/` | a transcription, `verus/spsc.rs` | `spsc/`, every interleaving of 3 values through a queue of capacity 1 | `spsc/`, 20 runs of 10⁶ values | `spsc/` |
| Fixed queue | not translated: `push` and `pop` write through raw pointers (`UnsafeCell`), which Aeneas cannot dereference | proved: the two sides never hold the same slot, only full slots are read, only empty ones written (~4 s) | passes (~0.5 s) | passes | pass |
| `EarlyTail` | — | rejected: the slot's permission has already been handed over (a type error, before any SMT) | found: "causality violation" (a concurrent read and write of the slot) | found in 16–20 of 20 runs | pass |
| `RelaxedTail` | — | **cannot be written**: vstd's atomics have no orderings | found: the same report | **never**: x86 keeps stores in order | pass |

- **Verus proves a transcription, not the code that ships.** It has no
  model of `std`'s atomics with orderings or of `UnsafeCell`. The proof is
  about vstd's `PCell`s and `AtomicUsize`, which carry ghost tokens, and
  `verus/spsc.rs` mirrors `spsc/src/lib.rs` line by line, by hand. The one
  annotated source of `IntervalSet` is out of reach here.
- **Verus's atomics are sequentially consistent.** A wrong ordering is not
  a failed proof but something the proof cannot state. Only loom checks
  the shipped code under a weak memory model (C++11's, as loom models
  it), and only loom found `RelaxedTail`.
- **loom is exhaustive, but only for the scenario it is given.** It tries
  every interleaving and every allowed weak-memory outcome of 3 values
  through 2 slots: enough to wrap around and to wait on a full queue. It
  proves nothing about longer runs or larger queues. Verus's proof holds
  for any capacity and any number of operations, about what it models.
- **The stress test depends on the hardware.** It found `EarlyTail` in
  most runs, since the consumer really does overtake the producer. It
  can never find `RelaxedTail` on x86-64, which keeps stores in order;
  on ARM it might.
- **Verus rejected the protocol bug by ownership, not by search.** The
  slot's permission is a linear ghost token; handing the slot over gives
  the token away, and writing the slot afterwards is a use of a moved
  value.
- **A proof can also reject correct code.** The first planted bug was the
  mirror image: the consumer stores `head` before reading the slot. loom
  passed it, and rightly: the slot being read is the one the queue always
  keeps empty, so the producer cannot reach it. Verus rejects it all the
  same, because the protocol it is proved against returns the slot only
  after the read. A proof is as strict as its protocol, and that protocol
  is stricter than needed.
- **The hard part was reused, not written.** The protocol, its invariants
  and their proofs (~400 lines) are Verus's own SPSC example, unchanged;
  the executable part (~200 lines) passed after one fix, a bound missing
  from a loop invariant. Writing such a protocol from scratch is the
  expensive part of a Verus proof of concurrent code, and is not measured
  here. What is proved is safety only: that values come out in order, and
  none is lost, is checked by loom and the stress test, not proved.
- **Aeneas's model is single-threaded.** Charon reads the crate. Aeneas
  translates the atomic loads and stores as calls to functions of its
  model of `std`, left for the user to define, and rejects the slot
  accesses through raw pointers. (It also rejects `Producer` and
  `Consumer`, for the `fn` type in their `PhantomData` marker; that one
  could be worked around.) A Lean model has no other thread to
  interleave with, so even with everything translated, a proof could
  only be about one thread.
- **Gobra was not tried.** In Go, `sync/atomic` is sequentially
  consistent, so `RelaxedTail` has no Go counterpart.

## TypeScript: LemmaScript, pdd-kit and tla-ts

`ts/src/intervalSet.ts` is the interval set in TypeScript: `contains`
(a binary search), `insertRange` and `removeRange`, written as idiomatic,
immutable TypeScript (`insertRange` returns
`[...s.slice(0, i), {lo, hi}, ...s.slice(j)]`). `removeRange` was ported
later, to measure a change (below). The ranges are numbers, and the specs
(`valid`, `mem`) are ordinary recursive TypeScript functions, which the
contracts name and the tests run. Three tools check this one file:

- **[LemmaScript](https://github.com/midspiral/LemmaScript)**: contracts
  in `//@` comments; `lsc gen --backend=lean` translates the file into a
  Lean method for Velvet 2, which generates the proof obligations; the
  rest is proved by hand in Lean, with Mathlib (`intervalSet.spec.lean`,
  `intervalSet.proof.lean`). Its Dafny backend translates the same file
  into Dafny, which Z3 checks; there the proof is hand-written additions
  to the generated `intervalSet.dfy`, which `lsc regen` keeps when the
  TypeScript changes.
- **[pdd-kit](https://github.com/githubnext/pdd-kit)** (Microsoft Research
  and GitHub Next): skills for a coding agent that plan a spec with you,
  then prove the code with Verus, LemmaScript, Pulse or a TLA+ model. Its
  TypeScript backend is LemmaScript's Lean backend, with extra checks. The
  agent workflow was not tried: it installs into the agent. Its
  command-line tools were run from a source checkout.
- **[tla-ts](https://github.com/aidenybai/tla-ts)**: translates TypeScript
  into TLA+ and model-checks it with its own port of TLC. Exported
  functions are the actions, exported boolean functions the invariants.
  `intervalSet.tla.ts` imports the real code and compares it with an
  array of booleans after every sequence of `insert(a, b)` and
  `remove(a, b)` with bounds in 0..6.

| | LemmaScript (Lean) | LemmaScript (Dafny) | pdd-kit | tla-ts |
|---|---|---|---|---|
| Result | proved: `valid` is kept, `insertRange` adds exactly `[a, b)`, `removeRange` removes exactly `[a, b)`, `contains` is exactly membership | proved: the same contracts | refused the code as written; accepted it after a 21-line rewrite (`ts/pdd`): no refusal in its report, and its trust gate passed | no violation in any of the 64 reachable sets |
| What it covers | integer bounds, any number of ranges, in LemmaScript's model of JavaScript (below) | the same; Dafny also checks every array read is in range | as LemmaScript (Lean), on its pinned `lsc` 0.6.19 and Lean 4.34, plus its checks that the TypeScript keeps to what the model translates faithfully | bounds 0..6, every order of inserts and removes, real JavaScript semantics |
| Hand-written | 40 `//@` lines in the TypeScript; ~190 lines of Lean lemmas and ~250 of proof (~100 and ~165 before `removeRange`) | the same `//@` lines, a 3-line helper (below), ~160 lines of Dafny: 5 short lemmas, the membership witnesses, and `removeRange`'s case analysis (~67 before) | the rewrite (14 lines added, 7 changed); the Lean proof adjusted to `lsc` 0.6.19 (~75 lines, mostly renamed hypotheses), the lemmas unchanged | a 24-line model, no proof |
| Check time | ~20 s from clean with Mathlib cached, ~2 s after a change | ~8 s (~3 s before `removeRange`) | ~10 s for its report, ~40 s for its trust gate (a Lean build and an axiom audit); ~5 min to set up from scratch | ~7 s |
| Planted bug (a range touching on the right is not merged) | found: the proof breaks where it must show the next range starts after `b` | found: one error, at the same step (`ValidFromIntro`'s precondition) | — | found: a two-step trace, `insert(1,2)` then `insert(0,1)` |
| Trusted | `lsc`'s translation and its model of JavaScript, Velvet's VC generator, the Lean kernel | `lsc`'s translation and model, Dafny, Boogie and Z3 | as LemmaScript, minus what its checks exclude | the TypeScript → TLA+ translation, the TLC port, the bounds |

- **Dafny cost a quarter of the Lean proof.** Without help, Dafny 4.11
  proved 6 of the 13 obligations, all the array-bounds checks included.
  Five lemmas turn the recursive `valid` and `mem` into index form (each
  a one-line induction), and with them Z3 closed every loop invariant on
  its own. The rest was witnesses for the membership postcondition: for
  each direction, which range holds `x`. About an hour, against a day for
  the Lean proof, which needed every arithmetic step spelled out. This is
  the Verus pattern again: an SMT solver is cheap on loops over sorted
  arrays, and the proof stays readable. It is also the same weakness. One
  invariant, `forall x :: lo <= x < hi ==> ...`, has no term for Z3 to
  instantiate it on (a *trigger*), so Dafny warned and the last step
  failed with no hint why. The fix changed the TypeScript: the invariant
  now calls `within(lo, hi, x)`, a 3-line function that exists only for
  the solver, and the Lean proof had to unfold it in two places.
  Running both backends on one file means writing contracts that suit
  both.
- **One step held on Z3's luck.** `insertRange`'s call to
  `ValidFromIntro` left Z3 to index into `s[0..i] + [Range(lo, hi)] +
  s[j..]` and split the cases around the merged range. It passed with
  Dafny's default seed, locally every time, but failed once on GitHub's
  runners (PR #31), and locally with 1 of 64 other seeds. Spelling out
  `r`'s three parts and the two seams (`s[i-1]` ends before `lo`, `s[j]`
  starts after `hi`), ~20 lines, made it pass on all 64.

- **LemmaScript's Lean model is not JavaScript.** Its documentation says
  so, and the proof inherits three gaps:
  - `number` is a mathematical integer. Nothing in the proof covers
    `insertRange(s, 0.5, 1.5)`, values past 2⁵³, or `NaN`, and
    TypeScript's type does not rule them out. `NaN` does break it; see
    "The number gap" below, and `lsc guard` for the fix.
  - An array read out of range gives a default value in Lean (`s[k]!`),
    where JavaScript gives `undefined`. Velvet does not ask for a proof
    that reads are in range. Here one read was unguarded (the binary
    search's `s[mid]`), and an `//@ assert mid < s.length` made Lean
    prove it. Aeneas and Verus check every read without being asked.
  - `//@ type … nat` is trusted: Lean's natural numbers stop at 0, where
    JavaScript goes below it.
- **The generated Lean did not compile, twice.** An `Int` index was
  passed to `Array.extract` (from `slice`), and `.toNat` was called on a
  `Nat`. The workaround was a `//@ type nat` index type. With `//@ verify`
  on the functions to prove, the helper predicates their contracts name
  were not translated at all. All three were compile errors, not false
  proofs.
- **The proof effort is Lean's.** `velvet_vcgen` and `omega` close the
  arithmetic; the merge loop and the spliced result are proved by hand,
  as in the Aeneas proof. It took about fifteen rounds. Most of the early
  ones were casts between `Int` and `Nat` that `omega` could not see
  through; quantifying over `nat` indices removed them. The Lean stays
  readable: the obligations are named after the TypeScript's `requires`,
  `ensures` and `invariant` lines.
- **pdd-kit checks what LemmaScript leaves out, and refuses idiomatic
  code for it.** Its report flagged the unguarded read and the `nat`
  values above. It also refused every `s[i]` whose index comes from a
  function call: TypeScript's types are not checked at run time, so the
  index could be a string such as `"__proto__"`, and the Lean model
  treats every object as plain data. Wrapping the call in a `Math`
  function (`Math.max(0, …)`) satisfied that rule but not the one for
  `nat` values, and three rounds of changes did not get the unit
  accepted at first.
- **On its own terms it accepts the unit, after a 21-line rewrite, mostly
  dead code**
  (task Tn442a). With its pins (`lsc` 0.6.19, Lean 4.34) in a scratch Lake
  package laid out as it expects, the report has no refusal left and
  `trust` prints "trust account: justified": every function has a
  kernel-checked proof, with no `sorry` and no unusual axiom. What it took
  (`ts/pdd/src/intervalSet.ts`):
  - an index from a helper is written `const r = Math.trunc(f(…)); if (r < 0)
    return …; const i: Index = r;`. Each rule wants its own evidence: a
    `Math` call to show a number, a guard to show at least 0, and neither
    accepts the other's. The guard never fires, and `lsc` drops
    `Math.trunc` on an integer, so in Lean the branch is `r < 0` on a
    natural number;
  - the binary search reads `s[mid]` only after `mid < s.length`;
  - `safeInt` tests `Math.trunc(x) === x`, which the rules accept, where
    `Math.floor(x) === x`, which gives the same answer for every `number`,
    is refused.

  The rules are syntactic, and the code they accept says less to a
  reader: three guards that cannot fire. The proof moved less: the
  lemmas were kept as they were, and the proof itself took renamed
  hypotheses (`lsc` 0.6.19 names them differently), trivial proofs for
  the 6 pure helpers (`trust` wants one per function), a line per dead
  branch, and two rewrites, in 9 builds. `ts/scripts/pdd-kit.sh`
  reproduces it. The agent workflow (`pdd-plan`, `pdd-prove`) was still
  not tried: it installs into the agent.
- **pdd-kit is heavy to run outside its installer.** Its tools need its
  native module (a Rust build, ~2 min) even to print a report, and it pins
  its own versions of everything: `lsc` 0.6.19 and Lean 4.34, while the
  current releases are 0.6.23 and 4.35. Its report refused to build a
  project on Lean 4.35. Its `install` fetches them, with Mathlib built,
  into a 4.6 GB folder of its own (`PDD_KIT_TOOLS_HOME`), in ~1.5 min.
- **tla-ts needs no annotations and runs the real code.** It describes
  JavaScript itself in TLA+ (its numbers, objects and exceptions), so it
  checks what the code does, not an idealized version of it. Like loom and property-based testing, it says
  nothing beyond its bounds: a `number` parameter takes the integers
  from -3 to 3 unless the type lists the values, as `0 | 1 | … | 6` does
  here. Its trace is minimal, since the search is breadth-first.
- **tla-ts checks steps, not threads.** Each exported function runs as
  one atomic step. To check an interleaving, a model has to split the code
  into steps by hand, so the SPSC queue was not tried: in TypeScript it
  would be a model of the protocol, not the code.
- **The npm side has its own risks.** `lemmascript` pulls in 218 packages,
  among them an AWS Bedrock SDK for its LLM-based `claimcheck`. And
  `npx lsc` in a folder without it installed silently downloaded and ran
  an unrelated npm package that happens to be called `lsc`. The Makefile
  calls `npx --no-install`.

### The Rust examples in TypeScript

`ts/src/arith.ts` and `ts/src/bst.ts` are `isqrt`, Barrett, Montgomery
and the BST in TypeScript (task Tkayqc), with the same specs, and
`ts/demo/` plants the Rust bugs in copies of them. Each runs under the
three TypeScript tools.

- **Machine arithmetic is written in `bigint`.** It is exact, as Rust's
  `u64` is, and LemmaScript reads it as integers, so the proof is about
  what runs. Rust's wrapping `u32` becomes `% 2^32`. The usual TypeScript
  for it, `Math.imul` and `>>>`, LemmaScript does not translate
  ("Unsupported Dafny method call: .imul()"; `>>>` gives Dafny that does
  not parse).
- **The BST is immutable**: `insert` returns a new tree that shares the
  untouched subtrees. A tagged union becomes a Dafny datatype, and the
  recursion is proved by induction. A mutable tree of objects, the usual
  TypeScript, has no model in LemmaScript. So the "ownership, aliasing"
  row becomes, in TypeScript, "use values", and the bug left is the
  planted one.
- **`isqrt`'s overflow does not exist in TypeScript**: `mid * mid` is
  exact below 2^53. The demo plants a hang instead (the midpoint rounded
  down, so `lo = mid` may not move), the bug that the Go port showed by
  wrapping.

| Planted bug | Dafny (LemmaScript) | tla-ts | fast-check |
|---|---|---|---|
| `isqrt`: midpoint rounded down (a hang) | `decreases expression might not decrease` | "A loop never ends: its iterations repeat a state", at `n = 1` | 20 of 20 runs, ~1 case, through a `node:vm` time limit per call |
| Barrett: `m` rounded up | postcondition of `barrettM` | **missed**: the first failing input is `x = 2 173 836` for `q = 3329`; with small moduli the error needs `x` past 2^31, and TLC lists only 32-bit integers | 20 of 20 runs, ~3 cases |
| Montgomery: three Newton steps | `QinvCorrect` fails (a time-out) | found at once: wrong for every `q ≡ 3, 5 (mod 8)`, so `q = 3` is in any small bound | 20 of 20 with uniform moduli, ~2 cases; **0 of 20** with the NTT's moduli (all `≡ 1 mod 8`), as in Rust |
| BST: a duplicate goes right | two postconditions of `insert` | 3-state trace: `insert(0)` twice | 20 of 20 with keys 0..7; 13 of 20 even over all of `u32`, since fast-check's generators favour small values and repeats |
| Fixed code | 193 + 14 verified, ~10 s + ~5 s | no violation, ~2 s each | every property passes |
| Hand-written for it | ~210 lines (Barrett ~60, Montgomery ~130, `isqrt` 9) + 74 (BST) | ~40 lines of models | ~80 lines of properties and tests |

- **Dafny with no Mathlib does the modular arithmetic by hand.** The
  Lean proof of Montgomery leaned on `ZMod`; in Dafny each congruence is a
  multiplier written out (`q·x = 1 + a·M`), and each product step an
  assertion, because Z3's nonlinear arithmetic gives up on more than one
  at a time. Newton's step, which doubles the correct bits of the
  inverse, took 38 lines; `{:isolate_assertions}` made it go through in
  seconds where the whole lemma timed out. About as much as Verus needed
  (~140 lines), more than Lean (~85).
- **A pure function's `ensures` is a lemma, not a fact callers get.** lsc
  puts it in a companion `<name>_ensures` lemma by default, so
  `montgomeryQinv`, which chains four `newtonStep`s, had to re-derive each
  step's bounds from its body, a nonlinear fact. Z3 did on amd64 in time,
  and timed out on arm64 (Z3 4.12.1 built from source). `//@
  inline-ensures` puts the bounds on the Dafny function itself, and all
  191 goals pass in ~14 s on both.
- **tla-ts runs TypeScript, bigints included**, so it model-checks the
  real functions. But its bounds are literal types, and TLC lists only
  32-bit integers: `u32::MAX` cannot be one ("4294967295 is outside the
  32-bit integers that TLC lists"; the action is silently not called,
  with a note). It found the hang without a timeout, by noticing that the
  loop repeats a state, which neither fast-check nor Dafny does.

#### The number gap

LemmaScript proves the code for a `number` that is an integer; at run time
a `number` is a double. Two cases here show what that leaves out.

- **The same reductions in `number`, as TypeScript usually writes them.**
  `barrettReduceNumber` and `montgomeryReduceNumber` compute in `number`,
  and their products pass 2^53 and are rounded. Dafny proves both: to it
  they are the bigint versions (`montgomeryReduceNumber`'s proof is one
  line, an equality with `montgomeryReduce`). At run time:
  - Montgomery is **wrong for about half of all inputs**, at every
    modulus tried, `q = 3` included, and fast-check finds it at once;
  - Barrett is **right anyway**: its estimate may be off by one `q`, and
    when the rounding crosses a multiple of 2^32 the true remainder was
    already in `[q, 2q)`, so the correction step absorbs it. No failure
    in all 2^32 inputs for four moduli, nor in 2·10^8 random pairs. That
    is an argument Dafny never sees, made by hand.
- **The interval set with inputs the model has no word for.**
  `insertRange(s, NaN, 5)` slips past `a >= b`, deletes the ranges it
  "merges" and returns an invalid set, which Lean and Dafny both prove
  cannot happen. `[2**53, 2**53 + 1)` is silently empty, since
  `2**53 + 1` rounds to `2**53`. `[0.5, 1.5)` is stored and behaves as a
  set of reals.
- **`lsc guard` closes the gap only for what a contract states.** It
  generates `intervalSet.guarded.ts`, which checks each `requires` at run
  time. At first that was only `valid(s)`: the integer assumption is the
  model's, not a clause, so nothing checked it. A `safeInt(x)` predicate
  (`Math.floor(x) === x` and within ±(2^53 − 1)), added as a
  precondition of `insertRange`, is `true` to LemmaScript, so the proofs
  are unchanged, and the guard then rejects all three inputs. The guard
  imports `./intervalSet.js`; with Node running TypeScript directly, the
  Makefile rewrites it to `.ts`.

### A state machine: an infusion pump's keypad

tla-ts should fit best where the state is small and the bug is in the
order of events. `ts/src/pump.ts` is a UI reducer for a pump's keypad
(task T65gsa): digits build an entry, `enter` stores it as the rate
(mL/h) or the volume (mL), and `mode` switches between the two. As UI
state often does, it keeps what the display shows next to what it is
derived from. The safety property is the one mode confusion breaks: the
unit on the display is the unit of the mode the pump is in, so a number
typed goes where the display says. `ts/demo/pump.ts` plants the bug: a
`mode` press in the middle of an entry changes the mode and leaves the
old unit on the display. Type `5`, press `mode`, `enter`: the display
said mL/h, and 5 is stored as the volume.

| Check | Fixed reducer | Planted bug |
|---|---|---|
| Feature tests (5 scenarios, one per feature, as a reducer usually gets) | pass | **pass**: none presses `mode` mid-entry |
| tla-ts, every key sequence (digits 0 and 1, entries of up to 2 digits) | holds: 160 states, ~3 s | violated: a 3-state trace, `digit(0)`, `mode`, ~3 s |
| fast-check, random sequences of up to 20 keys | passes | found in 20 of 20 runs, ~3 cases |

- **Exhaustive or random, the bug is shallow.** It needs two key presses
  in one order, so both find it at once. What misses it is the kind of
  test a reducer usually gets: one scenario per feature, each written as
  the feature is meant to be used.
- **The model is the code.** `pump.tla.ts` (18 lines) only wraps the real
  reducer in actions; the invariants are functions of `pump.ts`. Its
  bounds keep the state space small: with digits 0–2 and three-digit
  entries, the product of the entry, both stored values and the mode ran
  for over 10 minutes without finishing.
- **Not tried:** a step-split model of the SPSC protocol, to compare with
  loom and Verus (the task's other half).

## Async TypeScript: shared entities

`ts/src/reservations.ts` is a stock-reservation service written as a
service handler usually is: `reserve` and `cancel` work on shared items
and reservations through an async store, and every store or payment call
is an `await`. JavaScript runs one handler at a time, so a race can only
happen at an `await`: while one handler is suspended there, others run.
Two rules keep the shared entities consistent:
- stock changes only by a compare-and-set on the item's version, retried
  on conflict;
- a reservation is added and taken out by one atomic call each.

The invariant: once no handler is running, each item's stock plus its
reservations is what it started with, and stock is never negative.
`ts/demo/` plants three bugs, each in its own copy:
- **`lostUpdate`**: the compare-and-set's result is ignored, as if its
  retry loop had been dropped. A concurrent change is lost.
- **`reservationFirst`**: the reservation is written before the stock is
  taken. Sequentially this is correct. But a `cancel` that runs in
  between gives back stock that was never taken, and then the `reserve`
  fails.
- **`noCompensation`**: a declined payment does not put the stock back. A
  plain bug, not a concurrency bug.

Three tools were tried on it:
- **fast-check's scheduler** (`fc.scheduler()`) runs the real code. Every
  store and payment call goes through it, and fast-check chooses when
  each call takes effect and when each `await` returns. The property
  (`reservations.check.ts`) starts a batch of up to four `reserve` and
  `cancel` calls together, then checks the invariant once all have
  settled. The same property can also run the calls one after another,
  as an ordinary test would.
- **tla-ts** skips async functions ("tla-ts calls no reserve: it is
  async"). So `reservations.tla.ts` is a transcription: each handler is a
  state machine with one step per `await`, three handlers at once, every
  handler kind, id and quantity, every payment outcome, and every order
  of their steps.
- **LemmaScript** rejects any file with an `await` in it ("Unsupported
  expression: await store.getItem(sku)"; a `for (;;)` loop is refused
  too). Only the pure step, `adjusted` in `ts/src/stock.ts`, can be
  proved. Dafny proves it with no hand-written proof.

| Bug | Ordinary test (calls in sequence) | fast-check, scheduler | tla-ts model |
|---|---|---|---|
| `lostUpdate` | **missed**, 0 of 20 runs | 20/20 runs, median ~8 cases | found, 11-state trace (two reserves), ~22 s |
| `reservationFirst` | **missed**, 0 of 20 runs | 20/20 runs, median ~6 cases | found, 9-state trace (a reserve and a cancel), ~18 s |
| `noCompensation` | 20/20 runs, ~2 cases | 20/20 runs, ~3 cases | found, 5-state trace (one declined reserve), ~2 s |
| Fixed code | passes | 2 000 cases pass in ~1.5 s | 21 267 distinct states, no violation, ~27 s |
| What runs | the real code | the real code | a hand-written model of it |
| Written for it | — | a 76-line property, shared by both | a 78-line model, a copy per planted bug, and a ~130-line conformance check (below) |

- **The scheduler is the loom of async TypeScript.** It runs the shipped
  code, needs no model, and shrinks a failure to a readable schedule. For
  `reservationFirst` the schedule reads: `addReservation("r2")` takes
  effect, the cancel's `takeReservation("r2")` takes it back and returns
  the stock, then the reserve finds too little stock and fails. Unlike
  loom, its search is random, not exhaustive: a pass says that these
  orders were tried, not that all were.
- **Where the scheduler decides matters.** `s.scheduleFunction(f)` calls
  `f` at once and delays only its result. On the store, that would make
  every write take effect in the order the handlers made it, so only the
  resumption order would vary. The property wraps each call so that the
  scheduler decides when it takes effect and when its result returns, as
  with a database call. With `scheduleFunction`, all three bugs were
  still found here, but a bug that needs a write to land late would not
  be.
- **Ordinary tests miss both concurrency bugs, every time.** Run one
  after another, the same calls with the same property catch only
  `noCompensation`.
- **tla-ts is exhaustive, but only about the model.** It checks every
  order of every step of three handlers, so a pass is a guarantee within
  those bounds, which the scheduler cannot give. But the model is a
  second copy of the logic, kept in step by hand, like the SPSC
  transcription in Verus. Each planted bug needed its own hand-made copy
  of the model, and on its own, a bug planted in the code alone leaves the
  model green.
- **A conformance check ties the model to the code.** The model is plain
  TypeScript, so `reservations.conformance.ts` runs it in Node as well:
  a walk takes random enabled actions of the model and drives the real
  handlers in lockstep. Each real store or payment call waits until the
  model takes the matching step. After every action, the stock, its
  version, the reservations, and the call each handler waits in must
  agree. The map from model states to the calls they wait in is the one
  more hand-written part: 11 entries.

  | Bug planted in | `lostUpdate` | `reservationFirst` | `noCompensation` |
  |---|---|---|---|
  | the code only | differ, after ~20–50 walks | differ, at the first step | differ, after ~15 walks |
  | the model only | differ, after ~75 walks | differ, at the first step | differ, after ~2 walks |
  | both | agree | agree | agree |

  1 000 walks of the fixed pair agree in ~1 s, run by `npm test`. The
  last row is a check the demo did not have before: each hand-made buggy
  model matches its buggy code. It costs ~130 lines, about as much as the
  model. It checks that the two agree on the walks it tries, not on every
  behaviour, so it is a test of the model, not a proof that it refines
  the code. It also needed one change to the model: an exported
  `snapshot()` of its state, which tla-ts ignores.
- **Verification of the async code itself is out of reach for the tools
  here.** LemmaScript and tla-ts both stop at `await`. What can be proved
  is the pure core, which is easy to prove precisely because it holds no
  race. Keeping it in a module of its own (`stock.ts`) is forced by the
  tool, and it is good design anyway.
- **Out of scope here:** cancellation by `AbortSignal`, and timeouts. The
  in-memory store makes each call atomic, as a single-row database
  operation is; races between transactions are next.

### The same service in Rust, under loom

`reservations/` is the same service in Rust (task Tmmmp3): the store is
behind a lock, each of its methods takes the lock once, and the handlers
are threads. A store call is then as atomic as one `await` of the
TypeScript version, and between two calls of one handler any other can
run: a race behind correct locks. The three planted bugs are copies of
`reserve` in `planted`. `tests/loom.rs` runs every pair of handlers
(`reserve` of `r1` or `r2`, quantity 1 or 2, approved or declined, or a
`cancel`), on one item with a stock of 1, as the tla-ts model does, and
loom runs each pair once per interleaving of their lock acquisitions.

| | loom, every pair of handlers | Stress test: the failing pair on real threads |
|---|---|---|
| Fixed code | 100 pairs, 10 476 interleavings, all conserve the stock, 0.4 s | 0 of 100 000 runs broken |
| `lostUpdate` | found: two `reserve("r1")` | broken in 2 of 100 000 runs |
| `reservationFirst` | found: a declined `reserve("r1")` and a `cancel("r1")` | broken in 9 of 100 000 runs |
| `noCompensation` | found: an approved and a declined `reserve("r1")` | broken in 344 of 100 000 runs |
| Written for it | a ~130-line scenario generator and check | ~70 lines |

Three handlers at once are 1 000 scenarios, and loom's search grows
fast: without a bound, the first scenario alone ran for over 4 minutes.
With loom's preemption bound (`LOOM_MAX_PREEMPTIONS`), every scenario
conserves the stock: 481 440 interleavings in 23 s with at most two
preemptions, 2 954 216 in 97 s with three. A bounded run is a
guarantee only within its bound.

- **loom is the only tool here that is exhaustive on the code that runs.**
  fast-check's scheduler runs the real code but samples the orders;
  tla-ts tries every order, but of a model. loom tries every order of the
  Rust itself, within the scenario it is given, in well under a second.
- **The scenario is the bound, and it is hand-written.** loom checks the
  pairs the test enumerates; three handlers need a preemption bound, and
  a bug that needs four handlers is out of reach. Where tla-ts takes its
  bounds from the model's types, loom takes them from a loop in the test.
- **Real threads almost never show these bugs.** The failing schedule
  needs one thread to stop between two lock acquisitions, and the first
  thread usually finishes before the second starts: 2 runs in 100 000 for
  the lost update.
- **What it does not cover** is the async runtime itself. Each handler is
  a thread, not a future, so a bug in how a Tokio task is polled or
  cancelled is out of its scope; loom models threads, atomics and locks.

### The same service, proved in Verus

`verus/reservations.rs` transcribes `reservations/` into Verus (task
T0xa05), as `verus/spsc.rs` does the ring buffer, and proves that once both
handlers have returned, the stock plus what the reservations hold is what
it started with, whatever the interleaving.

- **A lock invariant is not enough; ghost tokens are.** Between two store
  calls of one handler, stock can be in flight: taken by a `reserve` but
  not yet reserved, or taken back by a `cancel` but not yet returned. The
  invariant counts it: `stock + reserved + in flight == START`. Each
  handler holds a `vstd` `GhostVar` with its own amount in flight, the
  lock holds the matching authority, and only the token's holder can
  change the amount. So a handler knows, from one call to the next, what
  it has in flight, and `reserve` and `cancel` must end with nothing in
  flight.
- **Each planted bug fails the proof in its own function** (`verus/
  demo_reservations.rs`: "12 verified, 3 errors"): the lost update fails
  `adjust`'s postcondition (the compare-and-set may not have written, so
  the stock was never taken); the reservation written first fails
  `add_reservation`'s precondition (nothing is in flight yet to reserve);
  the missing compensation fails `reserve`'s postcondition (stock is left
  in flight).
- **The cost**: 254 lines against ~120 of Rust, about half of them ghost
  state, the invariant and contracts; it verifies in ~1 s. The design took
  longer than the writing: the first version, with an array of tokens and
  a ghost index, did not type-check, since executable code cannot pick a
  slot by a ghost value.
- **What the transcription changes**, to keep the proof small:
  - two handlers, each with its token, and two reservation ids, a slot
    each. With n handlers, the invariant needs a sum over a map of tokens;
    loom has the same bound, as a loop in its test.
  - `put_item_if` compares the whole item, not just its version. Every
    write bumps the version, so the two agree, but proving that would need
    a ghost history of versions.
  - the payment's answer is an input of `reserve`, so every outcome is
    covered without a trusted stub.
- **Not proved: termination.** `adjust` retries its compare-and-set until
  it wins, as the Rust does, and under contention another handler can win
  every time. Its loop opts out of Verus's termination check, and
  `check-trusted` allows that one attribute in this file; what is proved
  holds whenever the handlers return. A retry bound would not help: a
  `cancel` that gives up putting stock back leaves it in flight.
- **Against loom**: loom checks the Rust itself, every interleaving of
  every pair of handler kinds, in 0.4 s, with ~130 lines of test and no
  proof; Verus covers every interleaving and every input of two handlers,
  on a transcription that must be kept in step by hand.

### Across processes: the database's isolation level

`ts/src/reservations.ts` keeps its store in memory, so each call is
atomic. Two instances of a service on one database race between
transactions instead, and the isolation level decides which interleavings
the database allows. `ts/src/orders.ts` reserves stock in Postgres, in
one transaction per `reserve`, retried on a serialization failure or a
deadlock, and adds a second invariant that spans rows: a customer's
reservations, over all items, stay within a quota. `reserve` comes in
two styles:
- **naive**: `select` the stock and the customer's total, decide in the
  application, then `update` the stock to the value it computed and
  `insert` the reservation;
- **locking**: lock the customer's row (`select … for update`), then
  take the stock with one conditional `update … set stock = stock - $2
  where stock >= $2`.

Two checks, each per style and isolation level:
- **Postgres 18 with fast-check's scheduler** (`orders.check.ts`). Each
  `reserve` of a batch of 2 or 3 runs on its own connection. The
  scheduler decides when each statement is sent and when its result
  reaches the application, and Postgres decides the rest: a statement can
  wait for a lock, or a transaction can be aborted. The invariants are
  read back after the batch. Each case takes ~25 ms.
- **A tla-ts model** (`orders.tla.ts`): two transactions, one step per
  statement, over a model of the database. Under read committed every
  statement reads the latest commit. Under repeatable read, reads come
  from a snapshot, taken at the transaction's first statement, and an
  `update` of a row changed since then aborts. Serializable adds a check
  at commit that nothing read has changed: serializable, but not
  Postgres's SSI. `scripts/orders-models.sh` checks one copy per
  configuration and invariant.
- **The model against Postgres, statement by statement**
  (`orders.conformance.ts`, task Tm0596). A walk takes random actions of
  the model and drives two real `reserve` calls in lockstep: each
  statement goes to Postgres when the model takes its step, and its result
  reaches the code only then. The model must wait on a lock exactly when
  the statement blocks in Postgres (has not returned after 150 ms), abort
  exactly when Postgres raises 40001 or 40P01, and agree on the committed
  rows and on where each transaction is, after every action.

| Style, isolation level | Stock conserved (Postgres / model) | Quota kept (Postgres / model) |
|---|---|---|
| naive, read committed | **broken**: lost update, within ~4 cases / 15-state trace | **broken** within ~2 cases / 15-state trace |
| naive, repeatable read | holds, 300 cases / 3 305 states | **broken**: write skew, within ~2–17 cases / 15-state trace |
| naive, serializable | holds, 300 cases / 3 353 states | holds, 300 cases / 3 353 states |
| locking, read committed | holds, 300 cases / 2 637 states | holds, 300 cases / 2 637 states |

- **The model and Postgres agree on all eight.** These are the textbook
  anomalies: read committed loses an update when two transactions both
  write the stock they computed, and snapshot isolation lets two
  transactions for one customer each see the other's reservation missing.
  Postgres's shrunk schedule for the write skew reads: T1 and T2 begin;
  each reads its item and finds the customer at 0; each updates a
  *different* item, so neither waits; each inserts; both commit, for 3
  against a quota of 2.
- **The fix is in the application, not only in the level.** The locking
  style is correct at read committed. Serializable makes the naive code
  correct, at the price of retries.
- **The test needs a database; the model does not.** The Postgres check
  runs the real SQL against the real engine, Postgres 18.7 from an image
  pinned by digest, in CI as a service container. Its search is random:
  300 cases per configuration, ~35 s in all. The model is exhaustive for
  two transactions in ~47 s, but it is a model twice over: of the
  application, kept in step by hand, and of the database.
- **The lockstep check found the model wrong, where the verdicts were
  right.** The model took a repeatable-read snapshot at `begin`; Postgres
  takes it at the transaction's first statement. In a walk where T1
  begins, T0 commits, then T1 reads the stock, the model read the old
  stock and went on, and Postgres read the new one and refused. All eight
  verdicts above came out right with the wrong model: the anomalies do
  not depend on when the snapshot is taken. With the snapshot moved to
  the first statement the verdicts are unchanged, and read committed,
  repeatable read and the locking style agree with Postgres on 200 walks
  each (~2 min for all).
- **Serializable differs by design, and the other way round.** The model
  was described as stricter than SSI. In 200 walks it never aborted where
  Postgres did not, and Postgres aborted 29 walks where the model went on:
  two transactions for different customers and items, where the sum over
  one customer's reservations conflicts with the other's insert. SSI's
  predicate locks cover pages or whole relations, not rows; an index on
  `reservations(customer)` brings it to 18, as the planner may still scan
  so small a table. Either extra abort only causes a retry, so the check
  ends a walk at one and counts it; any other difference still fails.
- **Cost.** The service is 61 lines, the Postgres property 74, the model
  121, the script that runs it per configuration 34, and the lockstep
  check ~240.

## Property-based testing

How much of what the proofs found would property-based testing (PBT) have
found? `pbt/properties.rs` states the specs of `src/` as proptest
properties, once. `tests/pbt.rs` runs them against the fixed crate, where
they hold. `demo/examples/pbt.rs` (`make pbt-demo`) runs them against the
planted bugs: 20 independent runs of up to 10 000 cases each. Each property
has two generators:
- **plain**: uniform over the input types, as written without knowing
  where the bugs are;
- **informed**: chosen with the domain in mind: small key ranges, so that
  keys repeat and ranges touch; edge values; the NTT primes the reductions
  are used with.

`lean/PlaygroundBuggy/Plausible.lean` (`make plausible-demo`) runs the same
checks with Plausible, Lean's QuickCheck, on the extracted Lean. Its
default `Nat` generator stays below 100; `W32` is uniform below 2³².

| Bug (found by the proofs) | proptest, plain | proptest, informed | Plausible, `Nat` | Plausible, `W32` |
|---|---|---|---|---|
| `isqrt`: `mid * mid` overflows | found (1st case) | found (1st case) | missed | found |
| `isqrt`: `hi - lo + 1` overflows at `n = u32::MAX` (not planted) | missed | found, behind the first bug | missed | missed |
| `lower_bound`: `len - 1` when `x` is above every element | found | found | found¹ | found¹ |
| `lower_bound`: underflow on an empty slice | found (~6 cases) | found | found | found |
| `IntervalSet`: touching ranges not merged | missed | found (~22 cases) | found | missed |
| Barrett: `m` rounded up, `x - quot·q` underflows | found (~2 cases) | found | missed | found |
| Montgomery: three Newton steps, not four | found (1st case) | **missed**: the NTT primes hide it | found (`q = 3`) | found |
| BST: a duplicate key goes right | missed | found (1st case) | found | missed |
| **Found** | **5 of 8** | **7 of 8** | **5 of 8** | **5 of 8** |

¹ The property fails, but shrinking reports only the empty-slice case.
proptest counts the two as separate kinds of failure; Plausible shows one.

- **With the right generator, PBT finds every bug, in milliseconds.** Each
  found bug fails within the first ~20 cases. A miss costs ~10 s for
  200 000 cases and finds nothing.
- **The generator decides what is found, and no single one finds
  everything.** The uniform generator never makes two keys equal or two
  ranges touch, so it misses the BST and `IntervalSet` bugs. The informed
  one misses Montgomery: the NTT primes are the moduli the code is used
  with, and the bug does not show for them, the same blind spot as the
  hand-written unit test in `demo/src/montgomery.rs`. The unplanted
  `isqrt` overflow shows only with `u32::MAX` among the edge values.
- **The informed generators were written knowing where the bugs are.**
  Generators written blind, from the specs alone, did as well or better
  (below, "Generators written blind"). A proof needs no generator at all:
  the Lean and Verus attempts failed at each bug, including the one
  nobody planted.
- **Cost.** The properties and generators are ~100 lines of Rust, about an
  hour with the specs already written; the Lean checks are ~80 lines.
  The proofs of the same functions are several hundred lines and days.
  PBT is the cheap first pass, and its counterexamples are useful while a
  proof is under way: a failing goal and a failing input point at the same
  line.
- **The specs have to be restated.** Verus specs on `Seq` and `Set` do not
  run, so the properties are rewritten in plain Rust. Lean's are
  propositions; Plausible needs a decidable `Bool` form, so they were
  rewritten too, about as long as the Rust. The extracted code itself runs
  under `#eval`, after unwrapping Aeneas's `Result` (an interaction tree
  now) with `Result.match`.
- **The race is out of reach for PBT.** `insert_shared_racy` needs a
  writer to slip in between two locks: a schedule, not an input.
  `demo/examples/race.rs` finds it by stress; only Verus proves its fix.

### Go: rapid and the fuzzer

`go/pbt/pbt.go` states the specs of `go/sorted` and `go/intervalset` as
[rapid](https://github.com/flyingmutant/rapid) properties, again with a
plain and an informed generator; plain is now rapid's default generator
for the type. `go test` runs them against the fixed code, as part of
`make gobra`. That makes them the only executable check of `IntervalSet`
on the Go side: Gobra could not prove its membership property, and
Perennial's proof (below) does not run the code. `go/demo`
has no `IntervalSet`, so `go/demo/intervalset` plants the bug of
`demo/src/interval_set.rs` in a copy of `InsertRange`, for this comparison
only. `make go-pbt-demo` runs each property 20 times against the planted
bugs, with two drivers:
- **rapid**: its own generation, a fresh seed per run, up to 10 000 cases;
- **fuzz**: Go's coverage-guided fuzzer (`go test -fuzz`) feeding the same
  properties through `rapid.MakeFuzz`, which reads rapid's choices from
  the bytes the fuzzer mutates; an empty corpus per run, up to 10 000 cases.

| Bug | rapid, plain | rapid, informed | fuzz, plain | fuzz, informed |
|---|---|---|---|---|
| `Isqrt`: `mid * mid` overflows | 20/20 (~12 cases) | 20/20 (~3) | 20/20 (~800) | 19/20 (~1 900) |
| `Isqrt`: `hi - lo + 1` overflows at `MaxUint32`, and the loop never ends | found | found | found | found |
| `LowerBound`: `len - 1` when `x` is above every element | 20/20 (~4) | 20/20 (~4) | 14/20 (~4 000) | 10/20 (~4 000) |
| `LowerBound`: `hi` is −1 on an empty slice | cannot be found: the answer is right | | | |
| `IntervalSet`: touching ranges not merged (planted here; not in Gobra's demo) | 20/20 (~72) | 20/20 (~21) | 3/20 (~6 400) | 6/20 (~4 700) |

The numbers in brackets are the median cases to the first failure.

- **rapid's default generators already find what proptest's uniform ones
  missed.** rapid favours small values and edge values such as
  `MaxUint32`. Small bounds make ranges touch, and `MaxUint32` hits the
  `Isqrt` overflow that only proptest's informed generator found. So
  "plain" finds everything here, and the informed generators only make
  failures come sooner.
- **Coverage guidance does not beat rapid's own generation, per case.**
  From an empty corpus the fuzzer needs ~4 000 cases where rapid needs
  ~4, and within 10 000 cases it misses `IntervalSet` in most runs. It
  runs ~20 000 cases a second, though: given 200 000 cases, 4 of 5 runs
  found the `IntervalSet` bug, after 37 000–95 000 cases and 2–10 s. Two
  limits of this setup: the fuzzer mutates rapid's encoded choices rather
  than typed inputs, and no seed corpus was given. Fuzzing with typed
  arguments was not tried.
- **In Go, an overflow is silent, and a bug can be a hang.** Rust's debug
  build panics at `hi - lo + 1`; Go wraps it to 0, and `Isqrt(MaxUint32)`
  then loops forever. The properties call the code under a 100 ms timeout,
  and a call that times out cannot be stopped: its goroutine keeps a core
  busy until the process exits. So the driver runs each rapid run in a
  child process, and ends it at the first hang, without shrinking.
  Otherwise rapid's shrinking leaves dozens of goroutines spinning.
- **Some of what Gobra finds is not a behaviour.** On an empty slice,
  `LowerBound` sets `hi` to −1 and still returns the right answer, 0.
  Gobra rejects it because the loop invariant `lo <= hi` is false at
  entry, but no test can see it. In Rust the same line underflows and
  panics, so there it is a real bug.
- **Cost.** The properties are ~110 lines of Go. Running them against the
  bugs and counting (child processes, the fuzzer's working directories,
  collecting its report from the worker process) took more: ~300 lines.
  Checking the fixed code in `go test` adds only a 24-line test file.

### TypeScript: fast-check

`ts/src/intervalSet.check.ts` states the interval set's specs as a
fast-check property, as `interval_set_prop` and `intervalSetProp` do (task
Tn61np): after each operation the ranges are non-empty, sorted and apart,
and `contains` agrees with a model of every operation so far at `a ± 1`
and `b ± 1`. It draws `removeRange` too, half the time, since the
TypeScript has it. `intervalSet.test.ts` runs it on the code, 1 000 cases
per generator; `demo/ports.pbt.ts` runs it 20 times, up to 10 000 cases
each, against the planted bug of `ts/demo/intervalSet.ts`.

| Bug | fast-check, plain (ends over `u32`) | fast-check, informed (ends below 32) |
|---|---|---|
| Interval set: touching ranges not merged | 1–5 of 20 (~900–5 300 cases) | 20/20 (~55–105 cases) |

- **fast-check sits between proptest and rapid.** Its integer generator
  leans towards small values less than rapid's, so the plain generator
  finds the bug in a few runs, where rapid finds it in all and proptest
  in none.
- **Drawing removes makes the bug rarer.** The informed generator needs
  ~4 times proptest's and rapid's cases (~22): only an insert can make two
  ranges touch, and here half the operations are removes. A property
  that covers more of the API catches each single bug later.
- **Cost.** 37 lines; ~35 s for the 40 runs of the demo.

### Generators written blind

The informed generators above were written knowing the planted bugs. To
measure what that knowledge was worth (task Tgar6), a fresh agent wrote
properties and generators in all three languages from a spec sheet alone
(`pbt/blind-spec.md`): each function's contract and signatures, no
code, no `demo/`, no proofs, no existing properties. It worked in a
sandbox with stubs that only compile, and harness files with every hint
removed. Its files are `pbt/blind.rs`, `go/pbt/blind.go` and
`ts/src/blind.check.ts`, with its own notes in `pbt/blind-notes.md`. The
same drivers then ran them as a third generator, `blind`, with the same
budgets: 20 runs, 10 000 cases each (100 in TypeScript, but for the
interval set).

| Bug | Informed | Blind |
|---|---|---|
| Rust `isqrt`: `mid * mid` overflows | 20/20 (1) | 20/20 (1) |
| Rust `isqrt`: `hi - lo + 1` at `u32::MAX` (not planted) | found | **missed** |
| Rust `lower_bound`: both bugs | found | found |
| Rust Barrett | 20/20 (3) | 20/20 (2) |
| Rust Montgomery | **0/20** (NTT primes) | 20/20 (2) |
| Rust `IntervalSet` | 20/20 (22) | 20/20 (16) |
| Rust BST | 20/20 (1) | 20/20 (1) |
| Go `Isqrt`, `LowerBound`, `IntervalSet` (rapid) | 20/20 each (3, 4, 21) | 20/20 each (2, 3, 12) |
| Go, the same with the fuzzer | 20/20, 15/20, 14/20 | 19/20, 9/20, 3/20 |
| TypeScript `isqrt` (a hang) | 20/20 (1) | 20/20 (1) |
| TypeScript Barrett | 20/20 (6) | 20/20 (1) |
| TypeScript Montgomery | **0/20** (NTT moduli) | 20/20 (3) |
| TypeScript BST | 20/20 (1) | 20/20 (6) |
| TypeScript interval set | 20/20 (59) | 20/20 (46) |
| TypeScript pump | 20/20 (3) | 20/20 (1) |

Medians of cases to the first failure in brackets. Proptest finds 7 of 8
bugs with either generator, a different one missed each time; rapid and
fast-check find every bug blind.

- **Knowing the bugs was worth nothing here; knowing the domain was.**
  The blind generators lean on what a careful tester knows about each
  kind of function: 0 and the top of `u32`, powers of two ± 2, perfect
  squares ± 1, multiples of `q`, values near `q·2^32`, endpoints drawn
  close together so that ranges touch, sorted keys for degenerate trees,
  and digit runs across mode switches. That covers the informed
  generators' knowledge without their blind spot. The informed ones drew
  Montgomery's moduli from the NTT primes, the moduli the code is used
  with, and those hide the bug; the blind ones drew any odd modulus.
- **Exact oracles find more than the property the bug breaks.** The blind
  properties check every clause of the contract against an exact answer
  in a wider type: Barrett's `barrettM(q)` against `⌊2^32/q⌋` (found in
  the first case), Montgomery's `qinv` against `q·qinv ≡ −1`, the
  interval set's ranges against the canonical ranges of a model, the
  pump step by step against a model of the reducer.
- **Its miss is the bug nobody planted.** The blind `isqrt` generator
  includes the top of `u32`, but in every run the planted overflow fails
  first, and shrinking stays on it; the informed generator's edges hit
  `u32::MAX` directly.
- **The spec sheet had to be right, and it was not.** The first Go
  property failed on the fixed code: it inserted `[0, 0)`, which the sheet
  said adds nothing, but the Go `InsertRange` requires `a < b`. The sheet
  was corrected and the agent changed only its generator. The other
  properties held on the fixed code as first written. Moving the files
  in took one mechanical change: the sandbox's stub `Range` derived
  `Debug` and the real one does not.
- **Cost.** ~7 minutes of agent time for ~880 lines (Rust 300, Go 230,
  TypeScript 350), about three times the informed properties, mostly in
  the models and the edge-case generators. The blind agent also wrote
  reference implementations in its sandbox, planted bugs of its own to
  check that its properties caught them, and deleted them. Running is
  slower: its Rust Montgomery check takes ~6 min for 20 runs, against
  ~12 s, shrinking a large `u64`.
- **A blind agent is still not a blind person.** It knows the classic
  bugs of each kind of code (two of the bugs it planted for itself, a
  touching range and a stale unit on a mode switch, are the planted ones
  here). So this measures a strong tester without inside knowledge, not
  a tester without experience.

## Spec drift, measured

A spec drifts when an edit leaves it weaker than what was meant, and
every check still passes. `scripts/spec-mutations.py` makes such edits
one at a time, the way they happen: a conjunct dropped, a precondition
added, a precondition nothing can meet, a shared definition loosened. It
then runs that tool's checks as CI does (the proof, the spec checks, the
demo check, or the tests) and records which ones notice. The full table
is in `target/spec-mutations.md` after a run (about an hour for all
tools, Gobra most of it).

| Tool | Drop a conjunct (`isqrt`) | Add a precondition | Unsatisfiable precondition | Loosen `lower_bound`'s spec |
|---|---|---|---|---|
| Aeneas + Lean, first | 🟡 the proof breaks: a tactic assumed the spec's shape | ❌ nothing | ❌ nothing | 🟡 the proof breaks: an `rcases` pattern assumed the shape |
| Aeneas + Lean, with contract tests | ✅ (the old tactic still breaks first) | ✅ contract test | ✅ contract test | ✅ (likewise) |
| Verus, first | ❌ nothing | ❌ nothing | ❌ nothing | ✅ spec checks: the uniqueness lemma and the "PR #1's answer is rejected" check |
| Verus, with contract tests | ✅ contract test | ✅ contract test | ✅ contract test | ✅ |
| Gobra | ✅ spec check | ✅ spec check | ✅ spec check | ✅ spec check |
| Flux, with contract tests | ✅ contract test | ✅ contract test | ✅ contract test | ✅ contract test (in the transcription) |
| Goose + Perennial, first | 🟡 the proof breaks: a `⟨…⟩` pattern assumed the spec's shape | ❌ nothing | ❌ nothing | 🟡 the proof breaks, likewise |
| Goose + Perennial, with contract tests | ✅ (the old pattern still breaks first) | ✅ contract test | ✅ contract test | ✅ (likewise) |
| LemmaScript (Dafny), first | ❌ nothing | ❌ nothing: `lsc regen` merges the new `requires` into the hand-written proof, which still verifies | ❌ nothing | not run |
| LemmaScript, with contract tests | ✅ contract test | ✅ contract test | ✅ contract test, and the Dafny proof | ✅ (`valid`, the interval set's invariant: TypeScript has no `lower_bound`) regeneration, and the Dafny and Lean proofs of `contains` |
| proptest, fast-check, tla-ts, first | ❌ nothing | n/a | n/a | not run |
| proptest, fast-check, tla-ts, with wrong implementations | ✅ the wrong-implementation check: "always 0" passes the weakened property | n/a | n/a | not run |

- **What catches drift is a spec check that goes through the contract.**
  Gobra's `specTestIsqrt` calls `Isqrt(131072)` and proves `r == 362` from
  the contract alone, with the uniqueness lemma. Drop a conjunct and the
  answer is no longer forced; add a precondition and the call no longer
  meets it. Every weakening broke it.
- **A spec check that restates the spec catches nothing.** The Lean and
  Verus uniqueness theorems for `isqrt` are about the formula
  `r² ≤ n < (r+1)²`, written out again, not about `isqrt`'s contract. They
  keep passing whatever happens to the contract. Lean and Verus now have
  contract tests too (`isqrt_contract_131072`, `isqrt_contract_max` and
  `lower_bound_contract_first_copy` in `SpecChecks.lean`; their
  counterparts in `src/spec_checks.rs`), about 75 lines with comments, and the
  rerun caught all eight weakenings. Perennial's
  (`perennial/FvEval/Proof/SpecChecks.lean`) call the function by
  `wp_apply` of its spec alone, never unfolding the code, and caught its
  four. LemmaScript's (`ts/src/arith.contract.ts`) are a second file that
  imports `isqrt`: lsc gives Dafny an imported function as an axiom that
  carries its contract and no body, so the two calls are proved from the
  contract alone. They caught `isqrt`'s three.
- **A shared definition is protected by its checks.** `lower_bound`'s spec
  is a named definition (`is_lower_bound`) that the contract and the spec
  checks both use, so loosening it breaks the checks, in Verus as in
  Gobra. The weakness is a spec written inline, in the contract alone.
  The interval set's `valid` is protected by its proofs instead: with
  "each range ends before the next starts" dropped, `contains`' binary
  search no longer meets its contract, so the Dafny and Lean proofs fail
  for a real reason, not a tactic's.
- **A proof that breaks is not a check.** Before the contract tests, Lean
  noticed two of the edits only because a tactic (`rcases`, `simp`)
  expected the old shape; a one-line change to the proof makes it pass
  again. A weaker spec is easier to prove, so a robust proof would have
  noticed nothing. With the contract tests, the tactic still breaks first
  for these two, so the build never reaches the new checks; they would
  fail regardless, since `r·r ≤ n` alone allows `r = 0`.
- **A precondition is the easiest drift to miss.** Adding one, even one
  nothing can meet (`n < 0`), makes the proof easier and leaves the spec
  checks of the formula untouched. Only a check that calls the function
  has to meet it. A precondition that still admits the test's input
  (`n < 200000` for `131072`) would get past one call, which is why
  `isqrt` is also checked at `u32::MAX`.
- **Properties drift the same way, and for a plainer reason.** A property
  is the spec, and it only ever runs against the code, which is still
  right; nothing else states the spec, so a weaker property passes. The
  demos still found their planted `isqrt` bugs, because those overflow or
  hang rather than return a wrong number. The countermeasure is wrong code
  on purpose: the `isqrt` property (`tests/pbt.rs`, `arith.test.ts`) and
  invariant (`src/arith.wrong.tla.ts`, sharing `src/arith.invariants.ts`
  with the model of the code) now run against three wrong
  implementations, "always 0", "one too few" and "one too many", each of
  which must be rejected. With a conjunct dropped, "always 0" gets through,
  and the rerun caught the edit in all three tools. Mutation testing
  (cargo-mutants, Stryker) would generate such wrong code automatically.

So the countermeasure is cheap: for each function, a spec check that
*calls* it with a fixed input and proves the exact answer from the
contract alone, as `go/sorted/spec_checks.go` does and as Lean and Verus
now do; for a property, a few wrong implementations it must reject.
LemmaScript has no such check here.

## Flux: refinement types

[Flux](https://github.com/flux-rs/flux) was tried on the three functions
and Barrett reduction, in `flux/`. It was not tried on Montgomery, the BST's
or `IntervalSet`'s specs, the idioms, or anything concurrent.

| | No overflow, index in bounds | Full spec |
|---|---|---|
| `isqrt` | proved with no annotation | proved on the shipped file: 1 line of spec, 2 invariant hints |
| `lower_bound` | proved with no annotation | proved in a transcription, with an extra argument, a trusted slice wrapper and an axiom |
| `insert_sorted` | proved, given 1 line on `lower_bound`'s result | **not stated**: see below |
| Barrett | needs `1 < q` and the bounds on `m` | proved in a transcription: 4 lemmas (15 lines), 5 calls to them, 1 trusted fact about `>>` |

**With no annotations at all.** Flux on the whole of `src/`, with overflow
checking on and no spec, took about a second (measured once, not in CI: take
`include` out of `flux/Cargo.toml`, and the specs out of `flux/src/`):
- In 17 of the 23 functions it checked, no arithmetic overflows, no index
  is out of bounds and nothing divides by zero. That includes
  everything in `bst.rs`, `isqrt` and `lower_bound`.
- The other six are correct when called as intended, but for reasons the
  types do not say:
  `insert_sorted`, `Barrett::new` and `reduce`, Montgomery's `reduce`, and
  `IntervalSet`'s `splice` and `trim`.
- On the buggy `isqrt` and `lower_bound`, it finds three of the four
  original bugs, the unplanted overflow included. The fourth, a wrong
  index, needs a spec.

The other provers check the same operations, but on code with loops they
need the invariants written, or, with Aeneas, proved by hand, before a
failure means anything.

**What it cannot say, or does not notice:**
- **No unbounded `forall` with the SMT solver.** Flux answers "unbounded
  quantifiers are only supported with the lean backend". `lower_bound`'s
  spec is therefore about one index `k`, an argument the code ignores;
  since `k` is arbitrary, this is the same statement. "Sorted" is an axiom
  that defines it.
- **That trick does not reach `insert_sorted`.** Its loop moves
  `v[i - 1]` to `v[i]`, so what is known at `k` after a step depends on
  what was known at `k - 1` before it, and the invariant has to be about
  all indices at once. This is an argument, not an experiment, and it
  should hold for `IntervalSet` too.
- **Overflow checking is off by default.** Without
  `check-overflow = "strict"`, Flux accepts the buggy `isqrt` against its
  full spec (`flux/demo/src/gaps.rs`). `make check-trusted` checks the
  setting.
- **Panics inside library calls are not tracked** by default. Flux has a
  `no-panic` setting for that, not tried here.
- **Termination is not checked.** A function that loops forever meets any
  spec (`gaps.rs` again). Unlike in Perennial, the `isqrt` hang does not
  get through, because the overflow behind it is an error.
- **An `include` pattern that matches nothing is silent**, so a renamed
  function would stop being checked. `make flux` counts the functions.

**Barrett needed the human insight again.** With the bounds as the struct's
invariant and nothing else, the solver ran for over 50 s on `reduce` with
no answer. One function per nonlinear step, each with an empty body, takes
the whole crate to about 2 s. The steps are those of the Verus proof.

**Detached specs avoid the copy.** `flux/src/lib.rs` includes the shipped
`src/lib.rs` as a module, `verus!` blocks and all, and the specs are in
another file. The demo includes `demo/src/lib.rs` in the same way, under
the same specs. A detached spec cannot add a statement to a body, though,
so a proof that needs a lemma call needs a transcription. To stable Rust
the annotations are nothing, so `cargo test` compares both transcriptions
with the shipped functions.

**Maturity.** Flux calls itself a prototype. It needs one exact nightly
Rust, and its dated releases are deleted after 30 days, so `make
flux-setup` builds it from a pinned commit. liquid-fixpoint is not pinned:
Flux's installer takes its rolling release, and two installs of the same
Flux commit got different builds of it.

**Not tried: its Lean mode**, which exports a function's obligations as
Lean theorems and accepts unbounded quantifiers. It would be the way to
`insert_sorted` and `IntervalSet`.

## Blood: contracts, properties and a model checker

[Blood](https://blood-lang.org) (Anomaly, MIT) is a systems language whose
first public release, 0.0.19, came out on 22 December 2026; 0.0.23 is used
here (task Tawe30). It has no prover. It is here because it builds into the
language what the other examples add as tools: contracts, trapping
arithmetic, property tests and a bounded model checker. `blood/fv` ports
`isqrt`, `lower_bound`, the interval set (on `u32`) and the pump's keypad;
`blood/demo` has the same planted bugs and runs copies of the same tests.

| Check | What it is | What it finds in `blood/demo` |
|---|---|---|
| Integer overflow | traps by default (`@overflow(wrap)` opts out) | both `isqrt` overflows, the unplanted one included (`isqrt(u32::MAX)` traps at `hi - lo + 1`), and `lower_bound`'s `len - 1` on an empty slice, as soon as a test reaches them |
| `requires` / `ensures` | checked on every call, at run time | `lower_bound`'s wrong index; the interval set's merge, **in the hand-written test**, which passes in Rust |
| Property tests | `test "…" (seed: u64, mut t: std.Tape)`, shrinking | as proptest: below |
| `pkg/verify` `explore` | every reachable state of a model, breadth-first, within a bound | the pump's mode confusion, "after 2 steps", 160 states |
| `pkg/verify` `conform` | replays every edge of a model's state space against the real code | the same bug, as a drift on `ModeKey` |

**The hand-written tests, with contracts.** `unit_tests.blood` is the
hand-written tests of `demo/src`. In Rust they pass on every planted bug.
In Blood, `insert and contains` fails: its fifth insertion leaves `[5, 10)`
and `[10, 45)` side by side, `contains` still answers right, and
`insert_range`'s `ensures canonical(…)` traps (`ensures_violation`). The
`isqrt` and `lower_bound` tests pass, as in Rust: they never reach the
inputs that fail.

**The properties**, with proptest's generators, 20 runs of up to 10 000
cases each (`make blood-demo`; run *r* draws seeds 10 000·*r* onwards):

| Function | Generator | Runs that fail | Median cases to failure | Failure | proptest (same generators) |
|---|---|---|---|---|---|
| `isqrt` | plain | 20/20 | 1 | `integer_overflow`; shrunk to `n = 131071`, the smallest that fails | 20/20 (1) |
| `isqrt` | informed | 20/20 | 1 | the same | 20/20 (1) |
| `lower_bound` | plain | 20/20 | 4 | `ensures_violation`, `integer_overflow`; shrunk to `[0]`, `x = 1` (proptest's: `[]`, the underflow) | 20/20 (6) |
| `lower_bound` | informed | 20/20 | 1 | the same | 20/20 (2) |
| `IntervalSet` | plain | 0/20 | – | – | 0/20 |
| `IntervalSet` | informed | 20/20 | 24 | `ensures_violation`; shrunk to `[11, 12)`, then `[0, 11)` | 20/20 (22) |

Each run takes 3–16 s, ~4 s of it compiling: the 120 runs took 12 min.
A shrunk case is reported as its draws (`2 11 12 0 11`: two ranges, then
their ends); the values above are decoded from them.

- **Contracts make every test a spec check.** A contract is checked
  wherever the code runs, so the interval set's invariant fails in a test
  written for something else. It finds nothing a test does not reach:
  the uniform generator still misses the touching ranges, in 0 of 20 runs.
- **Trapping arithmetic is Rust's debug build, always on.** The unplanted
  `isqrt` overflow, which in Go makes `Isqrt` loop forever, is a trap at
  its line.
- **The pump: the same result as tla-ts, and the same method.** As
  `pump.tla.ts` does, `PumpModel`'s `step` is the real reducer, with
  digits 0 and 1 and entries of up to 2 digits: 160 states, 672 edges,
  ~3 s with compilation, the bug found after two steps. `conform` adds what
  tla-ts does not have: `PumpSpec`, written apart from the reducer, derives
  the display from the mode, the entry and the stored values, and `conform`
  replays all its edges against the reducer. For the reservation model,
  `ts/src/reservations.conformance.ts` does this by hand, on random walks;
  here it is built in, and exhaustive within the bound.
- **Nothing is proved.** A passing `blood test` says what passing tests
  say. Blood's compiler proves two things: that a contract's predicates
  terminate and have no effects (`totality_violation`), and, for refined
  scalars (`type Small = u32 where self < 10`), simple ranges: it accepts
  `if x < 10 { x }`, `x % 10` and `x / 500000000`, and refuses a bound that
  needs a sum. A refinement on a `Vec` is refused: "an aggregate base cannot
  carry a law yet". So the interval set's invariant is an `ensures`, not a
  type.

**What took time** (the port and its checks took about an hour, most of it
learning the language from `blood guide`):
- Contract predicates may use only `for` loops over ranges and
  collections; a `loop` with `break`, or a closure, is a
  `totality_violation`. `sorted` and `canonical` are written as a `for`
  loop with a flag.
- A trap ends the test process, so `verify.check`, which returns a
  verdict, cannot count failures that trap. The measurement runs the test
  runner once per run, with `--seeds`, and reads its report.
- Property tests run only in Blood's VM, and their failure report gives
  the shrunk draws, not the values: `t.show` printed nothing.
- `blood test` replays stored failures before new cases, and skips tests
  whose result it thinks cannot have changed. The Makefile turns the
  second off (`BLOOD_NO_VERDICT_CACHE=1`); `scripts/blood-pbt.py` checks
  that every failure it counts lies in its own sweep.
- Blood loads only a package's own regular files, not a link, so
  `blood/demo` runs copies of `blood/fv`'s tests, made by the Makefile.

**Caveats.** Blood is days old and changes daily (five releases in four
days), with no compatibility before 1.0. Its security policy says the
ownership checker "still accepts some unsafe programs". Not tried:
ownership-heavy code (the BST), the arithmetic reducers, concurrency
(`pkg/verify` also checks linearizability) and the reservation service.

## Gobra v26.09: the problems met

Verus and Gobra work the same way, but Verus was polished, while Gobra
needed a workaround for almost every function, and could not verify
`IntervalSet` at all. Gobra has been used on production concurrent code
([VerifiedSCION](https://verified-scion.github.io)); on this sample it was
much less mature.

| Problem | Status |
|---|---|
| A quantifier inside a pure function crashes it under `--overflow`, so "sorted" is written out in every contract instead of being a predicate | filed: [gobra#1159](https://github.com/viperproject/gobra/issues/1159) |
| `append` and slice literals crash it under `--overflow`, so `InsertSorted` builds a new slice with `make` and a loop | [gobra#1132](https://github.com/viperproject/gobra/issues/1132), [slice literals added](https://github.com/viperproject/gobra/issues/1132#issuecomment-7715572108) |
| Doesn't know `uint ≥ 0`, or that `len(s)` fits in an `int`; contracts state both | [gobra#192](https://github.com/viperproject/gobra/issues/192), [#1028](https://github.com/viperproject/gobra/issues/1028) |
| The overflow check ignores short-circuiting (`mid == 0 \|\| a[mid-1] < x` reads `a[-1]`) | [gobra#816](https://github.com/viperproject/gobra/issues/816) |
| Silicon times out on transitivity between products: it forces Z3's legacy arithmetic solver, with which Z3 4.8.7 (Gobra v26.02) proves the query in 0.4 s and Z3 4.16.0 (v26.09) times out; Z3's current solver proves it in 0.1 s. `make gobra` uses Carbon (Boogie), which is unaffected | filed: [silicon#1043](https://github.com/viperproject/silicon/issues/1043) |
| Z3 does not find facts such as `x <= y ⇒ x*z <= y*z` by itself, so the arithmetic is split into small ghost lemmas, proved by induction | — |
| A proof (`n/mid` fits in `uint32`) passed in some runs and failed in others | fixed here with a lemma for `0 <= n/m <= n` |
| Eliminating an `exists` (`var k int :\| …`) timed out on `InsertSorted` | open; that spec test was left out |
| On a slice of structs, quantifiers with the trigger `{ rs[k] }` are silently unusable (`{ &rs[k] }` works) | filed: [gobra#1160](https://github.com/viperproject/gobra/issues/1160) |
| Very slow on `IntervalSet` (minutes per function), with "unexpected Viper error" crashes | — |
| The release notes show `var x T \|= P` from the PR description; the syntax that shipped is `var x T :\| P` | — |

Permissions are also easy to get wrong silently. If `InsertSorted` hands
*all* of its permission to `LowerBound`, everything `LowerBound` proved
about the slice is forgotten on return, because without permission the
slice may have changed. Callees take a quarter.

## Goose and Perennial: a second verifier for Go

[Perennial](https://github.com/mit-pdos/perennial) is a separation logic
(Iris) for Go, with [goose](https://github.com/goose-lang/goose) to
translate Go into GooseLang, its model of Go. It has moved from Rocq to
Lean 4, with goose in the same repository. `perennial/` is a Lake project
that pins a Perennial commit; nothing else is needed (no Rocq, no
container image).

| | Goose + Perennial |
|---|---|
| Setup | `make goose-tools` (builds `goose` and `proofgen` from the pinned commit); the first `lake build` builds Perennial: 12.6 min, 57 CPU-minutes, 2,810 jobs. Then ~55 s for all the proofs |
| Translation | `go/sorted` (with `sync.Mutex`), `go/arith` and `go/demo` as written, `append`, slice literals and `min`/`max` included. `go/intervalset` needed one change: goose refuses a struct copy from one memory place to another (`res[k] = rs[k]`), so its copy loops copy through a local |
| Specs | Iris triples, `{{ P }} f(args) {{ RET r; Q }}`: partial correctness. `go/sorted` has Gobra's specs; `go/intervalset` has Lean's and Verus's, about the set of values |
| Proofs | `go/sorted`: ~390 lines (no comments or blanks), ~140 more for `SortedSet`; 39 build rounds. `go/intervalset`: ~600 lines, 68 rounds (about 10 of them on one hang, below); then `RemoveRange`, ~645 more, 8 rounds. `go/arith`: ~340 lines, 9 rounds. Contract tests: ~90 lines |
| Planted bugs | 7 attempts, each failing once, on a line marked ✗ (`make goose-demo-check`): `mid * mid` in `Isqrt`; `hi` starting at `len - 1` in `LowerBound`, which covers its two original bugs; the racy insert; PR #1; the `IntervalSet` merge; Barrett; Montgomery. The `MaxUint32` hang is not found |
| Spec drift | the four weakenings of `scripts/spec-mutations.py`: two caught without contract tests, only because a tactic broke; all four with them |
| Axioms | Lean's standard three, for every theorem (`CheckAxioms.lean`) |

The proofs are tactic proofs, as in Lean, but about a heap: each loop
gets an invariant over the points-to facts of its variables and slices
(`wp_for`), and machine arithmetic goes to `word` and `omega`. For
`InsertRange`, the merge is a pure theorem (`merge_correct`, ~175 lines):
the merge loop's invariant and exit condition make
`rs[:i] ++ [lo, hi) ++ rs[j:]` valid, holding exactly the old values and
`[a, b)`. The heap proof then only shows that the code builds that list.
Gobra's contract had to state the same facts by index, and it did not
verify.

**Partial correctness misses hangs.** A triple says what holds *if* the
call returns. The planted `Isqrt` overflows `hi - lo + 1` at `n =
MaxUint32`, so `mid` stays 0 and the loop never ends. Gobra rejects the
overflow itself, since it checks every machine operation (`--overflow`).
Go's unsigned arithmetic wraps, and Perennial models it so: a wrap shows
only through its effect, and this effect is a hang. `wp_Isqrt_max_hangs`
(in `FvEval/Demo/Sorted.lean`) proves the triple for that call with the
postcondition `False`. The `mid * mid` overflow, whose effect is a wrong
answer, is found. (Verus and Lean prove termination as well, with
`decreases`.)

Each planted bug is the fixed code but for the bug, as in the Rust demo,
and each attempt is the fixed proof, failing at the obligation the bug
breaks. The planted `InsertRange` (the merge loop runs while
`rs[j].Lo < b`, not `<= b`) fails where the loop's exit must give
`b < rs[j].Lo`; a proved counterexample shows that inserting `[0, 5)` into
`[5, 10)` then gives an invalid result. PR #1's `LowerBound`, which returns
as soon as `a[mid] == x`, fails at that return: the invariant knows only
that the elements before `lo` are `< x`, not those before `mid`.

The problems met, each worked around in the proof:

| Problem | Workaround |
|---|---|
| `wp_load` does not find a field of a slice element (`rs[mid].Hi`) through the struct's generated `Access` instance | two lemmas that open the element, load the field and close it (`wp_load_elem_Lo`, `wp_load_elem_Hi`) |
| A loop condition comes out either as `P` or as `#(decide P) = #true`, with the branch left unreduced, depending on the context | the proof accepts both (`go.intoVal_inj`, then `simp`) |
| `word` ran for over 15 minutes, with no timeout or error, on one index equation (`k - j + i + 1` has no overflow) in one branch's context; the same goal passed in the other branch | the equation as a standalone lemma (`sint_shift`), which `word` proves at once |
| `iframe` does not see through a named conjunction (`"HI" ∷ (…)`), and `iexists` does not unfold a definition | `isplitl`, `unfold` |
| `word` does not know the value of a product or a quotient of words | `BitVec.toNat_mul`, `BitVec.toNat_udiv`, then `word` on the rest |
| `push_cast` hits the recursion limit on casts next to `2 ^ 32` | `Int.natCast_add`, `Int.natCast_mul` by hand |
| A module that fails to build cannot be imported, so each demo file defines its package's instances itself | instances with distinct names |

**What is trusted.** The Lean kernel; goose's translation; GooseLang's
semantics and Perennial's model of Go. `sync.Mutex`'s spec is not assumed:
it is proved against goose's translation of Go's own `sync`, down to
models of `sync/atomic` and the runtime's semaphores. The theorems take
each package's `Assumptions` as a hypothesis: what goose's output states
about the package (each function unfolds to its translation, each struct
field has its step rules). `make check-trusted` checks the proofs and the
generated files for escape hatches. Perennial itself has `sorry`
placeholders for types it does not model yet, such as `sync.Map`'s
internals; nothing here uses them, and `make goose` fails if a theorem
depends on `sorryAx`.

## Findings, recommendations and caveats

They are in [REPORT.md](REPORT.md): the verdict per approach, which bug
classes each catches, what a change costs, drift, which approach fits
which code, recommendations per language, and the caveats of this sample.
