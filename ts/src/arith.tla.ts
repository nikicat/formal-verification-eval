/**
 * A tla-ts model of `arith.ts`: each action calls one of
 * its functions on every value of its bounds, and `correct` checks the
 * result. tla-ts runs the TypeScript itself, bigints included, so the
 * bounds are the whole of the search: small values, and 2^31 - 1 as an
 * edge value (TLC lists only 32-bit integers, so `u32::MAX` cannot be one).
 *
 *     npx tla src/arith.tla.ts
 */
import { barrettM, barrettReduce, isqrt, montgomeryQinv, montgomeryReduce } from "./arith.ts";
import { isqrtOk } from "./arith.invariants.ts";

/** Moduli: Barrett takes any above 1; Montgomery the odd ones. */
type Q = 2 | 3 | 5 | 7 | 9 | 11 | 13;
type X = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 2147483647;

let ok = true;

export const barrett = (q: Q, x: X) => {
  if (barrettReduce(BigInt(q), barrettM(BigInt(q)), BigInt(x)) !== BigInt(x) % BigInt(q)) ok = false;
};

export const montgomery = (q: Q, x: X) => {
  if (q % 2 === 0) return;
  const qb = BigInt(q);
  const t = (BigInt(x) * qb) % (qb * 4294967296n); // below q·2^32
  const r = montgomeryReduce(qb, montgomeryQinv(qb), t);
  if (!(0n <= r && r < qb && (r * 4294967296n - t) % qb === 0n)) ok = false;
};

export const sqrt = (n: X) => {
  if (!isqrtOk(n, isqrt(n))) ok = false; // the invariant is in arith.invariants.ts
};

export const correct = () => ok;
