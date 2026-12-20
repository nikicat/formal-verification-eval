/**
 * The invariants of the tla-ts models of `arith.ts`, in a module of their
 * own so that two models share them: `arith.tla.ts`, where the code must
 * meet them, and `arith.wrong.tla.ts`, where wrong implementations must
 * break them. An invariant, like a spec, can be weakened by an edit and
 * still hold on correct code; only wrong code shows that it got weaker
 * (EVALUATION.md, "Spec drift, measured").
 */

/** `r` is the integer square root of `n`. */
export function isqrtOk(n: number, r: number): boolean {
  return r * r <= n && n < (r + 1) * (r + 1);
}
