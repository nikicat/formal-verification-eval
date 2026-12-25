# Formal verification across languages: what each approach is good for

This report compares the verification approaches tried in this repository,
across Rust, Go and TypeScript, with property-based testing (PBT) as the
baseline. It looks at four things: what it costs to keep a proof alive
as the code changes, how proofs and code drift apart, which kinds of code
each approach applies to, and which classes of bug each one catches.

Every claim below comes from code in this repository, which CI checks, and
the detailed measurements are in [EVALUATION.md](EVALUATION.md). Where a
claim goes beyond what was measured, it says so. As of December 2026.

## The approaches

| Family | Tools tried | How it works | Where the proof lives |
|---|---|---|---|
| **Proof over an extracted model** | Aeneas + Lean (Rust), Goose + Perennial (Go), LemmaScript → Lean (TypeScript) | The code is translated into a model in Lean: pure functions (Aeneas, LemmaScript), or a language with a heap and threads, about which you prove separation-logic triples (goose, Perennial). You prove theorems about the model, step by step with tactics. | A separate Lean file, about generated code |
| **Refinement types (SMT)** | Flux (Rust) | Types carry predicates (`usize{r: r <= n}`); the solver checks them and infers most loop invariants. | In signatures, on the code or in another file |
| **Auto-active verification (SMT)** | Verus (Rust), Gobra (Go), LemmaScript → Dafny (TypeScript) | Contracts, loop invariants and hints are annotations on the code; an SMT solver (Z3) discharges the obligations. You add hints where it gets stuck. | On the code itself, or next to it |
| **Bounded exhaustive exploration** | loom (Rust threads), tla-ts (TypeScript state machines and async protocols) | Every interleaving, or every sequence of actions, within a bound you choose, against assertions or invariants. | A test or model file |
| **Contracts and a model checker in the language** | Blood | `requires`/`ensures` checked at run time, trapping integer arithmetic, property tests with shrinking, and `pkg/verify`: every reachable state of a model within a bound, and a replay of the model against the code. No prover. | In the code, and in test files |
| **Proved model + differential testing** | a hand-written Lean model of `IntervalSet`, tested against the Rust code | A short executable model, written for clarity, is proved in Lean; the code is tested against the compiled model on random inputs, as AWS Cedar does. | A Lean file about the model, and a test |
| **Property-based testing: the baseline** | proptest, Plausible (Lean), rapid and Go's fuzzer; fast-check with its scheduler for async TypeScript | Random (or coverage-guided) inputs against executable properties. | A test file |

The code they were tried on, from simple to hard:
- three small functions: `isqrt`, `lower_bound`, `insert_sorted`;
- `IntervalSet`, a type with invariants, in Rust, Go and TypeScript;
- Barrett and Montgomery reduction (nonlinear and modular arithmetic);
- a binary search tree that writes through `&mut`;
- twelve idiomatic Rust snippets (iterator chains, `?`, closures);
- a sorted collection behind a lock, and a lock-free SPSC ring buffer;
- an async TypeScript service over shared entities (stock reservations),
  whose races happen at its `await`s, and the same service on Postgres,
  where they happen between transactions under each isolation level.

Each has planted bugs that must keep failing in CI.

## The verdict in one table

✅ strong · 🟡 works, with a cost · ❌ weak or out of reach · n/a cannot apply

| | Aeneas + Lean | Verus | Flux | Gobra | Goose + Perennial | LemmaScript (Lean / Dafny) | loom | tla-ts | Blood | PBT |
|---|---|---|---|---|---|---|---|---|---|---|
| Guarantee | ✅ all inputs, kernel-checked | ✅ all inputs | 🟡 all inputs, but no termination, and little about what a collection contains | ✅ all inputs (small functions only) | 🟡 all inputs, kernel-checked, but partial correctness: no termination | 🟡 all inputs, of an idealized model of JS | 🟡 all schedules within a bound | 🟡 all action sequences within a bound | 🟡 contracts and traps only on the inputs tested; `pkg/verify`: every state within a bound | ❌ sampled inputs |
| Effort to first green | ❌ high | ✅ low on simple code, 🟡 on invariants | ✅ lowest of the provers: no annotation for overflow and bounds in 17 of 23 functions; 🟡 for full specs | ❌ high, mostly the tool | ❌ high, the proof itself: about twice Lean's text on the functions, 1.5× on `IntervalSet` | 🟡 Lean high, Dafny moderate | ✅ low | ✅ low, no annotations | ✅ low: no proof; about an hour for four examples, in a language days old | ✅ lowest |
| Cost of a change | 🟡 more rounds, but local | ✅ local, few runs | not measured | n/a: no `IntervalSet` proof to change | 🟡 local, but more lines: `RemoveRange` in Go, 4 rounds to repair and 4 for the new proof | 🟡 `removeRange` in TypeScript, ~16 min: a shared helper had to go (callers see only its contract); `lsc regen` kept the proof but not across a changed line | ✅ none | ✅ none | not measured | ✅ none |
| Drift from the shipped code | ✅ regenerated and diffed in CI | ✅ none when the shipped file is annotated; ❌ in transcriptions | ✅ none: detached specs on the shipped file; 🟡 two transcriptions, compared by a test | ✅ none | ✅ regenerated and diffed in CI | ✅ regenerated and diffed in CI | ✅ runs the shipped code | ✅ runs the shipped code | ✅ runs the shipped code; `conform` checks it against a separately written model | ✅ runs the shipped code |
| Spec drift (a spec weakened by an edit; measured) | ✅ 4 of 4 with contract tests (0 of 4 before: two only because a tactic broke) | ✅ 4 of 4 with contract tests (1 of 4 before) | ✅ 4 of 4 with contract tests | ✅ 4 of 4: spec checks call the function and prove its answer | ✅ 4 of 4 with contract tests (0 of 4 before: two only because a tactic broke) | ✅ 4 of 4 with contract tests (0 of 3 before) | n/a: no spec | ✅ 1 of 1 with wrong implementations (0 before) | not measured | ✅ 2 of 2 with wrong implementations (0 before) |
| Idiomatic code | 🟡 4 of 12 Rust idioms as written | ✅ 9 of 12 | not tried | 🟡 | ✅ all the Go here as written (`append`, slicing, `min`, `max`, `sync.Mutex`), but for struct copies between two memory places | 🟡 pdd-kit's stricter rules refused it; it took a 21-line rewrite, mostly guards that never fire | ✅ | ✅ | n/a: Blood code, written for it; contract predicates may use only `for` loops | ✅ |
| Deep math (modular, `ZMod`) | ✅ | 🟡 sliced for Z3 | 🟡 Barrett in four lemmas, with one trusted fact about `>>`; Montgomery not tried | 🟡 Barrett and Montgomery, every congruence a written-out multiplier; a false goal spins until a time limit | 🟡 Barrett and Montgomery in core Lean: no `ZMod`; `grind` checks each ring identity, divisibility by written-out witnesses; a false goal fails at once | 🟡 Montgomery in `bigint`, Dafny: ~130 hand-written lines, each congruence a written-out multiplier | ❌ | ❌ | not tried | 🟡 finds bugs, proves nothing |
| Concurrency, locks | ❌ single-threaded model | ✅ | not tried | ✅ | ✅ | ❌ | ✅ | 🟡 steps split by hand | not tried | ❌ |
| Async code (races at `await`) | ❌ no `async`: Charon drops coroutines, Aeneas emits no functions | 🟡 `async fn` and `.await` verify, as sequential code; the races only in a threaded transcription, with ghost tokens per handler (two handlers) | not tried | n/a: Go has goroutines, not `await` (see locks) | n/a, as for Gobra | ❌ rejects `await` | 🟡 the same service with threads for handlers: every interleaving of the real code, 0.4 s; not the async runtime itself | 🟡 skips async functions: a hand-written step model | not tried | ✅ fast-check's scheduler, on the real code (random, not exhaustive) |
| Memory orderings | ❌ | ❌ cannot state them | not tried | ❌ (Go has none weaker) | ❌ (Go has none weaker) | ❌ | ✅ only one | ❌ | not tried | ❌ |
| Trusted base | small: Lean kernel + translation + `std` models | Verus + Z3 + vstd | Flux + liquid-fixpoint + Z3 + its specs of `core`; here also three assumptions | Gobra + Viper + Z3 | Lean kernel + goose + Perennial's model of Go (`sync.Mutex` proved against Go's own source) | lsc + its JS model + Lean or Dafny/Z3 | loom's memory model | the TS→TLA+ translation, the TLC port | the Blood compiler, VM and `pkg/verify`; its ownership checker is documented to accept some unsafe programs | the generator |

## Bug classes: who catches what

The rows are the kinds of bug the planted bugs (and one unplanted one)
represent. "Found" means the check failed on the buggy code. A proof
"finds" a bug by failing at the false step, and that failure alone does
not say "false" rather than "too hard"; a counterexample does.

| Bug class (example here) | Provers (Lean, Verus, Gobra, Perennial; Flux where named) | LemmaScript | loom | tla-ts | PBT |
|---|---|---|---|---|---|
| **Integer overflow** (`isqrt`: `mid * mid`; `hi - lo + 1` at `u32::MAX`, not planted) | ✅ Lean, Verus, Gobra, and Flux with its overflow checking on, including the unplanted one; Perennial finds `mid * mid` but not the unplanted one, whose effect in Go is a hang (below) | ❌ cannot be stated: `number` is a mathematical integer | n/a: loom explores thread schedules; on sequential code it is one test | ❌ default bounds are -3..3 | 🟡 `mid*mid` at once; `u32::MAX` only with edge values in the generator |
| **Out-of-range index, underflow** (`lower_bound` on an empty slice) | ✅ | 🟡 Lean: only reads you `assert`; Dafny checks every read | n/a: loom explores thread schedules; on sequential code it is one test | ✅ JS semantics | ✅ within a few cases |
| **Broken data-structure invariant** (`IntervalSet`: touching ranges not merged) | ✅ Lean, Verus, Perennial; Gobra could not finish the proof at all | ✅ both backends | n/a: loom explores thread schedules; on sequential code it is one test | ✅ two-step trace | 🟡 a uniform generator misses it; small values (rapid, informed proptest) find it |
| **Wrong for a rare domain value** (Montgomery: right for the NTT primes, wrong for `q = 3`) | ✅ | ✅ Dafny: `QinvCorrect` fails (a time-out, not a counterexample) | n/a: loom explores thread schedules; on sequential code it is one test | ✅ `q = 3` is in any small bound: wrong for every `q ≡ 3, 5 (mod 8)` | 🟡 the informed generator *missed* it, the uniform one found it |
| **Nonlinear arithmetic** (Barrett: `m` rounded up) | ✅ (all needed the same human insight, Flux included) | ✅ Dafny, with ~60 hand-written lines | n/a: loom explores thread schedules; on sequential code it is one test | ❌ the first failing input is past any small bound, and TLC lists only 32-bit integers | ✅ |
| **Ownership, aliasing** (BST: a duplicate key goes right) | ✅ | ✅ on an immutable tree (a mutable one has no model) | n/a: loom explores thread schedules; on sequential code it is one test | ✅ 3-state trace | 🟡 only when keys repeat |
| **Race behind correct locks** (a writer slips between two locks) | ✅ Verus, Gobra, Perennial; Aeneas cannot model threads | ❌ | ✅ every interleaving; the reservations' lost update in 2 handlers, where real threads show it in 2 of 100 000 runs | n/a: TypeScript has no threads; an async lock would be a model | ❌ a schedule, not an input; `go test -race` misses it too |
| **Protocol ordering** (SPSC `EarlyTail`) | ✅ Verus, by ownership of a ghost token, in a transcription | ❌ | ✅ | 🟡 would need a hand-made step model | ❌ |
| **Weak memory ordering** (SPSC `RelaxedTail`) | ❌ Verus's atomics are sequentially consistent | ❌ | ✅ **the only one** | ❌ | ❌; a stress test on x86 never sees it |
| **Lost update across an `await`** (reservations: a compare-and-set's failure ignored) | ✅ Verus, on a threaded transcription with ghost tokens; Lean: no `async`; Gobra: n/a, no `await` | ❌ rejects `await` | ✅ in the Rust port, handlers as threads | ✅ in a hand-written step model | ✅ with fast-check's scheduler, in ~8 cases; an ordinary test missed it in 20 of 20 runs |
| **Order of writes across `await`s** (reservations: reservation written before the stock is taken; a `cancel` in between) | ✅ Verus, on a threaded transcription with ghost tokens; Lean: no `async`; Gobra: n/a, no `await` | ❌ | ✅ in the Rust port | ✅ in the model | ✅ with the scheduler; an ordinary test missed it in 20 of 20 runs |
| **Half-done update on failure** (reservations: a declined payment keeps the stock) | ✅ Verus, on a threaded transcription with ghost tokens; Lean: no `async`; Gobra: n/a, no `await` | ❌ | ✅ in the Rust port | ✅ | ✅ any test |
| **Lost update between transactions** (naive SQL `reserve` at read committed) | n/a: no model of a database | n/a: no model of a database | n/a: no database | ✅ in a model of the isolation levels | ✅ fast-check's scheduler on real Postgres, within ~4 cases |
| **Write skew** (a per-customer quota under snapshot isolation, Postgres's repeatable read) | n/a: no model of a database | n/a: no model of a database | n/a: no database | ✅ in the model | ✅ on real Postgres, within ~2–17 cases |
| **Hang, non-termination** (`Isqrt(MaxUint32)` in Go wraps and loops) | ✅ Gobra, as the overflow behind it; Verus and Lean also prove termination. Flux too finds the overflow, but accepts a loop that never ends. ❌ Perennial: its triples are partial correctness, and it proves the hanging call with the postcondition `False` | ✅ `decreases` fails (TypeScript port: midpoint rounded down) | n/a: loom explores thread schedules; on sequential code it is one test | ✅ "a loop never ends": it detects the repeated state, no timeout | 🟡 only with timeouts, and a hung goroutine cannot be stopped |
| **Mode confusion** (a pump keypad: `mode` mid-entry leaves the old unit on the display) | not tried | not tried | n/a: no threads | ✅ a 3-state trace, `digit`, `mode` | ✅ 20 of 20 runs, ~3 cases; the feature tests pass |
| **Input outside the model** (`0.5`, `2**53`, `NaN` in TypeScript) | n/a | ❌ proves a `NaN`-breakable `insertRange` and a `number` Montgomery that is wrong for half of all inputs; `lsc guard` rejects them only once a contract states `safeInt` | n/a | 🟡 real semantics, if the bounds include them | 🟡 the `number` Montgomery at once; `NaN` only from a generator of doubles |
| **Wrong spec** (the spec does not say what was meant) | ❌ no tool catches it | ❌ | ❌ | ❌ | 🟡 a second, independent statement of intent |

Two things only the provers report, which can be a cost or a feature:
- **Non-behavioural defects.** In Go, `LowerBound` on an empty slice sets
  `hi` to −1 and still returns the right answer. Gobra and Perennial
  reject it; no test can see it. In Rust the same line panics, so there it
  is a real bug.
- **Correct code that a proof rejects.** An SPSC consumer that frees its
  slot before reading it is safe, because that slot is never reachable by
  the producer. loom passes it; Verus rejects it, because the protocol it
  is proved against is stricter than needed.

## Maintenance: what a change costs

`IntervalSet` gained `remove_range` after its proofs were done. The change
was made as it would be without proofs: a shared helper (`splice`) was
generalized. The Go version got the same change, with the same helpers,
and its Perennial proof was repaired and extended; so did the TypeScript,
with its LemmaScript proofs.

| | Aeneas + Lean | Verus | Goose + Perennial (Go) | LemmaScript (Lean / Dafny) |
|---|---|---|---|---|
| Existing proofs that broke | only where they used `splice`'s spec | the same | only `InsertRange`'s copy loops, which moved into `splice` | `insertRange`'s, through `splice`, until it was undone |
| Repair | ~175 lines, 2 build rounds | ~130 lines, 2 runs | ~230 lines, 4 rounds | none; two hand merges in Dafny |
| New proof | ~240 lines, ~14 rounds | ~140 lines, 3 runs | ~415 lines, 4 rounds | Lean ~170 lines, ~9 rounds; Dafny ~70 lines, 2 runs |
| Code reshaped for the tool | yes, a helper split out | no | no | yes, a shared helper inlined |

What this shows, and what else was seen:
- **Breakage is local in all three.** A change to a helper costs a re-proof
  of the helper's lemmas, not of its callers: everything about the merge
  loop stood.
- **A proof about lists, not indices, is cheaper to extend.** Perennial's
  new pure theorem, stated with `Valid` and `Mem` of appended lists, went
  through on its first build; Lean's, by index, took most of its 14
  rounds.
- **SMT absorbs the arithmetic; interactive proofs spell it out.** Lean
  needed many more rounds for the same structure: each case of "which part
  of the list an index falls in" is written by hand.
- **SMT proofs are brittle in their own way.** In Verus, one large function
  hit Z3's resource limit and had to be split, and an unrelated change
  can time one out. In Dafny, one invariant had no term Z3 could
  instantiate it on, and the last step failed with no hint why. The
  fix changed the *source*: a helper function that exists only for the
  solver. Gobra had a proof that passed in some runs and failed in others.
- **A hand-written model can be tied to the code by a test.** The tla-ts
  model of the async service runs in Node too, so a conformance test
  walks it at random and drives the real handlers in lockstep, one store
  call per model step. A bug planted in the code alone or in the model
  alone was caught, within 1 to ~75 walks; it cost about as many lines
  as the model.
- **Generated models shift under the proof.** Aeneas names loops by
  position, so inserting a loop renumbers the rest, and the old theorem
  fails against different code, not with a missing name. The diff of the
  generated file is the only warning.
- **Tool upgrades break proofs.** Verus changed its `&mut` syntax once;
  LemmaScript's generated Lean differs between releases, and twice did not
  compile at all; pdd-kit pins older versions of everything. Gobra v26.09
  had 8+ problems: crashes, a solver regression, a docs mismatch. Pin
  every version and run the proofs in CI.
- **Bounded checks and PBT cost nothing to keep.** They run the shipped
  code, so a change can only make them fail, never make them stale.
  The bounds and generators do need review when the domain changes. The
  Montgomery miss shows that a generator tuned to today's inputs hides
  tomorrow's bug.

## Drift: how proofs and code come apart

| Kind of drift | Where it bites | What prevents it here |
|---|---|---|
| **Proof is about a copy of the code** | Verus's copy of the three functions (`verus/lib.rs`), Verus's SPSC transcription, Flux's `lower_bound` and Barrett, the tla-ts model of the async reservation service, the Lean model of `IntervalSet`, any hand-written TLA+ model | For the tla-ts model: a conformance test runs the model and the real code in lockstep on random walks, and caught a bug planted in either one alone. For the Lean model: a differential test compares the ranges after every operation, found the planted bug in a median of 28 cases, and shares PBT's blind spots. For Flux's transcriptions: a test compares them with the shipped functions on random inputs. Otherwise nothing checks a transcription. Annotate the shipped file instead: `src/interval_set.rs` is one source that cargo, Verus and Aeneas all build; or keep the specs in another file, as Flux's detached specs do for `src/lib.rs`. Not possible where the tool lacks a model, as for atomics with orderings. |
| **Generated model is stale** | Aeneas's `Funs.lean`, LemmaScript's `.def.lean` and `.dfy.gen` | CI regenerates and diffs against the checked-in copy (`make check-fresh`, `make ts`). |
| **The tool's model of the library or the language** | Aeneas's `Vec::insert` is stricter than Rust's; vstd's `count` is too weak to use; LemmaScript's `number`, array reads and objects are not JavaScript's | Not caught by any check. Known only by reading the model, and recorded in EVALUATION.md. |
| **Escape hatches** | `sorry`, `assume`, `external_body`, `trusted`, `{:axiom}`, … | `make check-trusted` rejects them in all verified code, in all languages, but for three documented assumptions of the Flux proofs, all in one file. It also checks that Flux's overflow checking, off by default, is on. |
| **Spec drift** | The spec no longer says what was meant | Measured with `scripts/spec-mutations.py` (27 weakenings across nine tools; see EVALUATION.md, "Spec drift, measured"). Caught only by a spec check that calls the function and proves its exact answer from the contract: Gobra's `specTestIsqrt` caught all four weakenings. Lean's and Verus's checks restated the formula and caught none of `isqrt`'s three; with such contract tests added (about 75 lines), they catch all eight. Perennial's contract tests (~90 lines) catch its four, Flux's (~20 lines) its four, LemmaScript's (~20 lines, in a file that imports `isqrt` and so sees only its contract) its three. A shared definition (`is_lower_bound`) is also caught by its uniqueness check. Without contract tests, LemmaScript's `lsc regen` merges an added precondition silently. A PBT property or tla-ts invariant is the spec and only runs against correct code, so a weaker one passes; run against a few wrong implementations it must reject, it catches the weakening. |

## Applicability: which approach fits which code

| Kind of code | Best fit here | Notes |
|---|---|---|
| Small pure functions, loops over arrays | Verus; LemmaScript → Dafny | SMT closes most of it with no hints; a quarter of Lean's proof text. |
| Existing Rust with no specs yet | Flux | No overflow, no division by zero, every index in bounds: 17 of the 23 functions of `src/` with no annotation, in about a second. It is a floor, not a proof of what the code does. |
| Data structures with invariants | Verus or Lean, about equal | Witnesses, triggers and case splits make SMT proofs as long as Lean's (~400 lines each for `IntervalSet`). |
| Number theory, modular arithmetic | Aeneas + Lean | Lean works in `ZMod` and proves the Newton step as one ring identity; Verus needed slices small enough for bit-blasting. |
| Nonlinear inequalities | Either | Same human insight, similar effort. |
| Code that writes through `&mut` | Aeneas + Lean | The translation turns borrows into values: the idiomatic loop was proved as written. Verus needed loop isolation off. |
| Idiomatic Rust, iterator chains | Verus | 9 of 12 idioms as written, against 4 of 12 for Aeneas, which has no model of most of `Iterator`. |
| Generic code over `T: Ord` | Lean | Mathlib's order theory carries over; Verus needed the order laws proved first. |
| Shared state behind locks | Verus, Gobra, Perennial | All three reject the race that `go test -race` and tests miss. |
| Lock-free code, memory orderings | loom | No verifier tried here can state a memory ordering. loom is exhaustive, but only for the scenario it is given. |
| Async TypeScript over shared entities | fast-check's scheduler, plus a tla-ts step model where exhaustiveness is worth a second copy | No verifier tried accepts `await`. Ordinary tests missed both races; the scheduler found them in a few cases on the real code. Prove only the pure core, in its own module. |
| Transactions on a shared database | fast-check's scheduler against the real database, per isolation level; a model of the isolation levels for an exhaustive search | Both found lost updates at read committed and write skew at repeatable read, and nothing at serializable or with row locks. The model also models the database, so check it against the database statement by statement: that found it taking snapshots at `begin`, not at the first statement, though all its verdicts were right. Its serializable level is not Postgres's; SSI aborted more, not less. State the isolation level each transaction needs. |
| A new language with checks built in | Blood | Run-time contracts made a hand-written test catch the interval set's broken invariant, which it misses in Rust; `pkg/verify` found the pump's bug as tla-ts did, and replays a separate spec against the code. Nothing is proved, and the language is days old. |
| State machines, reducers, protocols in TypeScript | tla-ts | No annotations, runs the real code, gives a minimal trace. Bounds are small by default, and must be: a pump keypad's state space ran for over 10 minutes until the model allowed only two digits. Its mode-confusion bug, missed by feature tests, came out in a 3-state trace, and fast-check found it as fast. |
| TypeScript that must be correct for all inputs | LemmaScript, with care | Contracts sit in the TypeScript, but the proof is about integers and plain objects; guard the inputs at run time. |
| Go beyond small functions | Goose + Perennial | It verified `IntervalSet`, a slice of structs with invariants, which Gobra could not, with Lean's and Verus's specs; at about 1.5× Lean's proof text. Its triples do not prove termination. |

**Out of reach for every approach tried here** (not measured, from the
tools' documented limits): I/O, FFI and `unsafe` beyond what a tool
models; floating point; timing and performance; UI behaviour; anything
whose correctness is not a property of the code alone.

## By language

- **Rust** has the most options, and the clearest split:
  - **Verus** for most code. It is fast, the proofs sit on the shipped
    file, it handles locks, and it accepts idiomatic Rust.
  - **Aeneas + Lean** for deep properties. Its trusted base is small, it
    can use Mathlib, and the code can be tied to an existing formalization
    (as in Microsoft's verification of SymCrypt), but it covers
    sequential, safe Rust only.
  - **Flux** as a cheap first layer: no overflow, indexes in bounds, often
    with no annotation, and the shipped file stays untouched. It cannot
    easily say what a collection contains, and does not notice a hang.
    Turn its overflow checking on.
  - **loom** for anything lock-free.
  - **proptest** first, always.
- **Go** has two verifiers, with opposite costs:
  - **Gobra** puts the specs on the Go code and needs no proof script, but
    worked only on small functions, with a workaround for almost each one,
    and failed on the data structure. Pin its version and budget time for
    the tool.
  - **Goose + Perennial** (now in Lean 4, no Rocq needed) took the Go as
    written and verified everything tried, the data structure and the
    `sync.Mutex` included, with only standard axioms. The cost is the proof
    itself: a Lean tactic proof about a heap, about twice Lean's text on
    the small functions. Its triples are partial correctness, so a hang is
    not found: add a timeout test, or a PBT property with one.
  - **rapid** properties (plus the race detector) are still the cheap
    first check, and the only one that runs the code.
- **Blood**, days old, has the checks in the language rather than as
  tools: contracts on every call, overflow traps, property tests and a
  bounded model checker. None of it proves anything; all of it runs on
  every `blood test`.
- **TypeScript** has young tools with real promise:
  - **tla-ts** is the cheapest exhaustive check for stateful logic.
  - **LemmaScript** gives two proof routes from one annotated file, but
    proves an idealized JavaScript. With Dafny, its proof was a quarter
    the length of its Lean proof.
  - **pdd-kit** adds checks that close the model gaps, but refuses
    idiomatic code, and it is heavy to run. Its trust gate passed once the
    code carried guards that never fire, to satisfy rules that are
    syntactic.
  - **For async code over shared state**, nothing verifies the code as
    written. fast-check's scheduler finds races at `await`s on the real
    code, in a few cases each. A tla-ts model of the protocol, one step
    per `await`, is exhaustive but must be kept in step by hand.

## PBT as the baseline

| | PBT | Formal verification |
|---|---|---|
| Bugs found here | 7 of 8 with the best generator per tool; no single generator found all 8 | 8 of 8, the unplanted overflow included |
| Cost | ~100 lines and an hour per language, with the specs already written | hundreds of lines and days per data structure |
| Speed | milliseconds to the first failure | seconds to minutes per check |
| Knowledge needed | where the bugs are likely to be, to write the generator | none about the bug; a lot about the tool |
| Output | a minimal counterexample | a failing proof step (not always "false" rather than "too hard") |
| Concurrency | threads: out of reach (a schedule, not an input); `await`s: fast-check's scheduler makes the schedule an input | locks: yes; memory orderings: loom only; `await`s: only as a hand-written model |

- **PBT is the right first step everywhere.** It found most bugs in the
  first ~20 cases, its counterexamples point at the same line as a
  failing proof goal, and it keeps working as the code changes.
- **Formal verification pays where PBT is blind:**
  - bugs that need a rare input nobody thought to generate (Montgomery's
    `q = 3`, the unplanted `u32::MAX` overflow);
  - races behind locks;
  - protocol orderings;
  - guarantees for *every* input: security boundaries, arithmetic at the
    edges, invariants that a whole system relies on.
- **Writing the spec is the shared cost.** PBT needs the spec in
  executable form, so the properties were restated from the proofs' specs
  in every language. Once the spec exists, PBT is nearly free and a proof
  is the expensive part.

## Recommendations

1. **Start with PBT, with two generators**: a uniform one and one with
   small values and edge values. It is cheap, and it finds most bugs.
2. **Add a check of the interleavings for anything with state, threads or
   `await`s**: loom for Rust threads; fast-check's scheduler for async
   TypeScript; tla-ts for TypeScript state machines, or for an async
   protocol as a step model.
3. **Verify where a missed bug is expensive**, choosing by the kind of
   code, as in the applicability table:
   - Flux for "never overflows, never out of bounds", before any full spec;
   - SMT tools (Verus, Dafny) for code and invariants;
   - Lean for mathematics and for the smallest trusted base;
   - in Go, Perennial beyond small functions, with a separate check that
     nothing hangs.
4. **Put the proof on the shipped code.** Annotate the shipped file, or
   regenerate the model in CI and diff it. Never maintain a transcription
   unless no tool models the real code, and then say so.
5. **Keep four checks in CI**, whatever the tool:
   - no escape hatches;
   - pinned tool versions;
   - spec tests, so that the spec rejects the known-bad answers;
   - a check that goes through each spec, so that an edit that weakens it
     fails: a contract test that calls the function and proves its exact
     answer, or, for a property, wrong implementations it must reject.
6. **Write down what the model leaves out**, such as JavaScript's numbers,
   memory orderings, a library model stricter than the library, or, for a
   partial-correctness logic, termination. That
   is where the bugs that a green proof cannot see will be.

## Caveats

- **The sample is small.** It is a handful of functions and data
  structures, with all proofs written by one agent, using the existing
  proofs as patterns. The ratios between tools are indicative; the
  absolute times are not those of a person new to the tools.
- **PBT's informed generators were written knowing where the bugs are.**
  Generators written blind, by a fresh agent from the specs alone, found
  every planted bug in Go and TypeScript, and 7 of 8 in Rust: the one it
  missed is the bug nobody planted, and it found Montgomery's, which the
  informed generators miss (EVALUATION.md, "Generators written blind").
  A blind agent still knows the classic bugs of each kind of code.
- **The Lean proofs could likely be shorter** with more of Aeneas's
  automation. The same goes for the Perennial proofs, which were a first
  use of its tactics, without Mathlib.
- **Flux was tried on less**: the three functions and Barrett. Its Lean
  mode, which lifts its main limit, was not tried.
- **Blood was tried on four examples**, in a release four days after its
  first: the small functions, the interval set and the pump; not on
  ownership, arithmetic or concurrency.
- **The versions are pinned and dated.** The exception is Flux's
  liquid-fixpoint, which its installer takes from a rolling release. Gobra's problems are those of
  v26.09, and LemmaScript and tla-ts are pre-1.0 and change fast.
