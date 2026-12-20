/**
 * Contract tests for `isqrt`: calls on fixed inputs whose answers are
 * proved from `isqrt`'s contract alone. lsc copies an imported function's
 * contract, not its body, so Dafny sees only the `ensures`. A weakened or
 * narrowed contract no longer pins the answer, and the proof fails
 * (EVALUATION.md, "Spec drift, measured"). The same checks as
 * `go/sorted/spec_checks.go` and `lean/Playground/SpecChecks.lean`.
 */
import { isqrt } from "./arith.ts";

/** 362² = 131 044 ≤ 131 072 < 131 769 = 363². */
export function isqrtAt131072(): number {
  //@ ensures \result === 362
  return isqrt(131072);
}

/** The largest `u32`: the answer is 65 535, and 65 536² is 2³². */
export function isqrtAtMax(): number {
  //@ ensures \result === 65535
  return isqrt(4294967295);
}
