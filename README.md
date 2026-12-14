# rust-lean-playground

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

## Layout

```
src/lib.rs                       the verified crate (with regression tests from the counterexamples)
demo/src/lib.rs                  the original, buggy crate
demo/examples/counterexamples.rs the bugs, run against the buggy crate
scripts/extract.sh               Charon + Aeneas for one crate
lean/Playground/{Types,Funs}.lean   generated: do not edit
lean/Playground/Spec.lean        specs and proofs
lean/PlaygroundBuggy/…           generated from demo/, plus the failing proof attempt
lean/CheckAxioms.lean            the axiom check run by `make verify`
.github/workflows/ci.yml         CI: tests, freshness of the generated Lean, proofs, demo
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

## CI

`.github/workflows/ci.yml` runs two jobs:

- **Rust tests**: `cargo test` for both crates.
- **Formal verification**:
  - downloads `aeneas`, `charon` and `charon-driver` from the Aeneas nightly
    release built from the pinned commit (nothing is compiled), and installs
    the nightly Rust toolchain `charon-driver` loads;
  - `make check-fresh`: regenerating the Lean from the Rust must reproduce
    the checked-in files, so the proofs are about the code as it is;
  - [`lean-action`](https://github.com/leanprover/lean-action): installs
    Lean, fetches Mathlib's build cache, and runs `lake build`, which checks
    the proofs;
  - `make verify` (no `sorry`, standard axioms only) and `make demo-check`
    (the buggy crate still fails with its four errors).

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
