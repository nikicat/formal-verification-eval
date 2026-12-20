/**
 * `src/arith.tla.ts`, on the planted bug of `montgomery` in `demo/arith.ts`
 * (three Newton steps). One model per bug, since TLC stops at the first violation.
 *
 *     npx tla demo/arith.montgomery.tla.ts
 */
import { montgomeryQinv, montgomeryReduce } from "./arith.ts";

/** Moduli: Barrett takes any above 1; Montgomery the odd ones. */
type Q = 2 | 3 | 5 | 7 | 9 | 11 | 13;
type X = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 2147483647;

let ok = true;

export const montgomery = (q: Q, x: X) => {
  if (q % 2 === 0) return;
  const qb = BigInt(q);
  const t = (BigInt(x) * qb) % (qb * 4294967296n); // below q·2^32
  const r = montgomeryReduce(qb, montgomeryQinv(qb), t);
  if (!(0n <= r && r < qb && (r * 4294967296n - t) % qb === 0n)) ok = false;
};

export const correct = () => ok;
