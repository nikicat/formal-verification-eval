/**
 * `src/arith.tla.ts`, on the planted bug of `barrett` in `demo/arith.ts`
 * (m rounded up). One model per bug, since TLC stops at the first violation.
 *
 *     npx tla demo/arith.barrett.tla.ts
 */
import { barrettM, barrettReduce } from "./arith.ts";

/** Moduli: Barrett takes any above 1; Montgomery the odd ones. */
type Q = 2 | 3 | 5 | 7 | 9 | 11 | 13;
type X = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 2147483647;

let ok = true;

export const barrett = (q: Q, x: X) => {
  if (barrettReduce(BigInt(q), barrettM(BigInt(q)), BigInt(x)) !== BigInt(x) % BigInt(q)) ok = false;
};

export const correct = () => ok;
