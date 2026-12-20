/**
 * A tla-ts model of `bst.ts` with its planted bug: every sequence of inserts of
 * keys 0..3, checked against a plain array of booleans.
 *
 *     npx tla demo/bst.tla.ts
 */
import { bst, contains, empty, insert as insertKey, type Tree } from "./bst.ts";

type Key = 0 | 1 | 2 | 3;
const N = 4;

let tree: Tree = empty();
let bits: boolean[] = [false, false, false, false];

export const insert = (k: Key) => {
  tree = insertKey(tree, k);
  const next = [...bits];
  next[k] = true;
  bits = next;
};

/** The tree is a search tree, and holds exactly the keys the bitmap holds. */
export const matchesBitmap = () => {
  if (!bst(tree)) return false;
  for (let x = -1; x <= N; x++) {
    if (contains(tree, x) !== (x >= 0 && x < N && bits[x])) return false;
  }
  return true;
};
