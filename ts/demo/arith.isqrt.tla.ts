/**
 * `src/arith.tla.ts`, on the planted bug of `isqrt` in `demo/arith.ts`
 * (the hang: tla-ts reports that a loop repeats a state). One model per bug, since TLC stops at the first violation.
 *
 *     npx tla demo/arith.isqrt.tla.ts
 */
import { isqrt } from "./arith.ts";

type X = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 2147483647;

let ok = true;

export const sqrt = (n: X) => {
  const r = isqrt(n);
  if (!(r * r <= n && n < (r + 1) * (r + 1))) ok = false;
};

export const correct = () => ok;
