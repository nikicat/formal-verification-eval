/**
 * The `isqrt` invariant of `arith.tla.ts` against wrong implementations,
 * each of which it must reject. "Always 0" and "one too few" meet r·r ≤ n
 * and break only n < (r+1)²; "one too many" breaks only r·r ≤ n.
 *
 * EXPECTED TO REPORT A VIOLATION of `someWrongAccepted`: that is the state
 * in which the invariant has rejected all three. If it reports no error,
 * the invariant accepts a wrong implementation.
 *
 *     npx tla src/arith.wrong.tla.ts
 */
import { isqrt } from "./arith.ts";
import { isqrtOk } from "./arith.invariants.ts";

type X = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 2147483647;

let zeroRejected = false;
let fewerRejected = false;
let moreRejected = false;

export const alwaysZero = (n: X) => {
  if (!isqrtOk(n, 0)) zeroRejected = true;
};

export const oneTooFew = (n: X) => {
  if (!isqrtOk(n, Math.max(isqrt(n) - 1, 0))) fewerRejected = true;
};

export const oneTooMany = (n: X) => {
  if (!isqrtOk(n, isqrt(n) + 1)) moreRejected = true;
};

export const someWrongAccepted = () => !(zeroRejected && fewerRejected && moreRejected);
