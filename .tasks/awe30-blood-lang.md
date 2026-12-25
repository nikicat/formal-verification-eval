---
status: todo
tags: [new-tool, blood, pbt, model-checking]
---
# Evaluate Blood (blood-lang.org)

## Goal
Decide whether Blood belongs in the evaluation, and if so port the small
functions and `IntervalSet` to it and run its checks on the planted bugs,
as for the other languages.

## Research (2026-12-25)
Sources: https://blood-lang.org/, https://github.com/anomalyco/blood
(branch `dev`: README, `.github/SECURITY.md`, `docs/guide/{README,traps,
testing,language}.md`, `pkg/verify`), and its releases page.

- **What it is:** a systems language from Anomaly (anomalyco), MIT,
  self-hosted, compiling to native code (LLVM/Clang 16+ in the toolchain)
  and WebAssembly. Early pre-alpha: v0.0.19, the first public release,
  came out on 22 Dec, and v0.0.23 on 25 Dec. No compatibility before 1.0;
  no outside pull requests. Not `jkindrix/blood`, a different project of
  the same name.
- **Memory:** single ownership, value semantics, inferred borrows, no
  lifetimes, no GC; `std.Unsafe` only for `std`, the compiler and `ffi`
  packages. SECURITY.md: the ownership checker "still accepts some unsafe
  programs".
- **Integers:** `+ - *`, negation, shifts and division trap by default;
  `@overflow(wrap)` opts in to wrapping; conversions wrap silently.
- **Effects:** `needs { … }` lists the services a function uses,
  `fails { … }` its errors; `provide { … }` swaps them (e.g. in tests).
- **Contracts are run-time only.** `requires` / `ensures { r => … }` trap
  with `requires_violation` / `ensures_violation`; SECURITY.md: "They are
  not proofs." Refinement types (`type Month = u8 where …`) are checked at
  compile time for literals only, otherwise they trap; `T.check(x)` gives
  an `Option`. The compiler does prove that some methods terminate and
  are pure (`totality_violation`). No SMT or prover, none planned that
  the docs mention.
- **Testing:** `test` blocks; property tests via `std.Tape`
  (`t.draw<T>()`, `t.uint_span`, `t.vec`, …) or
  `verify.property(seed:, trials:)`, shrinking (heuristic), `--seeds`,
  `--replay`, `--fuzz`.
- **Model checking (`pkg/verify`):** an explicit-state checker over a
  hand-written `Model<S, A>` (`init`, `actions`, `step`, `check`):
  breadth-first, bounded by `MaxStates`/`MaxDepth`, with liveness and
  deadlock checks. Verdicts are `Proved` (whole space), `Bounded` and
  `Sampled` ("never a proof"). `conform` replays the explored edges
  against the real code (`Sut`), and `refine` checks an abstraction
  function, so the model can be tied to the implementation, as tla-ts's
  model is not.
- **Platforms:** binaries for Linux x86-64 and arm64 (glibc 2.27+,
  Clang 16+), macOS arm64, experimental Windows.

## Where it would fit
Not as a prover: in the tables it sits with PBT and tla-ts.
- Contracts and trapping arithmetic turn the `isqrt` overflow and the
  `lower_bound` underflow into test failures, as Rust's debug build does;
  a hang stays a hang.
- `pkg/verify` is a candidate for the pump and the reservation service,
  next to tla-ts: exhaustive over a bounded model, plus `conform` to the
  real code. That pair is the interesting comparison.
- Its own docs make the safety claims provisional (unsound ownership
  checker, daily breaking releases); pin the version as for Gobra.

## Next
1. Install v0.0.23 for linux-arm64, pinned by SHA-256
   (`d91624e00ac7560d213b17b6e0e44bd147710971a15a4fbd6985bf6efb506d7e`),
   in the devcontainer, not via `install.sh`.
2. Port `isqrt`, `lower_bound` and `IntervalSet` with contracts, plant the
   same bugs, and run property tests with plain and informed generators.
3. Model the pump (and the reservation service) with `pkg/verify`, run
   `conform` against the port, and compare with tla-ts on the same bugs.
4. Record in EVALUATION and the REPORT tables, or record why not.
