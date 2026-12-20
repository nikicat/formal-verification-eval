/**
 * The tla-ts model of `../src/intervalSet.ts`, run on the buggy copy here: every sequence of `insert(a, b)` and
 * `remove(a, b)` calls with bounds in 0..6, checked against a plain array
 * of booleans.
 *
 * `npx tla src/intervalSet.tla.ts` searches every state those calls reach
 * (the sets of values in 0..5) and checks `matchesBitmap` in each.
 */
import { contains, insertRange, removeRange, valid, type Range } from "./intervalSet.ts";

type Bound = 0 | 1 | 2 | 3 | 4 | 5 | 6;
const N = 6;

let set: Range[] = [];
let bits: boolean[] = [false, false, false, false, false, false];

export const insert = (a: Bound, b: Bound) => {
  set = insertRange(set, a, b);
  const next = [...bits];
  for (let x = a; x < b; x++) next[x] = true;
  bits = next;
};

export const remove = (a: Bound, b: Bound) => {
  set = removeRange(set, a, b);
  const next = [...bits];
  for (let x = a; x < b; x++) next[x] = false;
  bits = next;
};

/** The ranges are valid, and hold exactly the values the bitmap holds. */
export const matchesBitmap = () => {
  if (!valid(set)) return false;
  for (let x = -1; x <= N; x++) {
    if (contains(set, x) !== (x >= 0 && x < N && bits[x])) return false;
  }
  return true;
};
