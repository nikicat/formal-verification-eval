/**
 * `src/bst.ts` with the planted bug of `demo/src/bst.rs`, for
 * `make ts-demo`: `insert` has no case for a key already in the tree, so a
 * duplicate goes right, below a node with the same key.
 */

export type Tree = { kind: "leaf" } | { kind: "node"; key: number; left: Tree; right: Tree };

export function empty(): Tree {
  return { kind: "leaf" };
}

/** `x` is a key of `t`, wherever it is. */
export function has(t: Tree, x: number): boolean {
  //@ decreases t
  if (t.kind === "leaf") return false;
  return x === t.key || has(t.left, x) || has(t.right, x);
}

/** Every key of `t` is below `k`. */
export function allBelow(t: Tree, k: number): boolean {
  //@ decreases t
  if (t.kind === "leaf") return true;
  return t.key < k && allBelow(t.left, k) && allBelow(t.right, k);
}

/** Every key of `t` is above `k`. */
export function allAbove(t: Tree, k: number): boolean {
  //@ decreases t
  if (t.kind === "leaf") return true;
  return t.key > k && allAbove(t.left, k) && allAbove(t.right, k);
}

/** The search-tree order, at every node. */
export function bst(t: Tree): boolean {
  //@ decreases t
  if (t.kind === "leaf") return true;
  return allBelow(t.left, t.key) && allAbove(t.right, t.key) && bst(t.left) && bst(t.right);
}

/** Whether `x` is in the tree, by search. */
export function contains(t: Tree, x: number): boolean {
  //@ requires bst(t)
  //@ ensures \result === has(t, x)
  //@ decreases t
  if (t.kind === "leaf") return false;
  if (x < t.key) return contains(t.left, x);
  if (x > t.key) return contains(t.right, x);
  return true;
}

/** The tree with `x` added. */
export function insert(t: Tree, x: number): Tree {
  //@ requires bst(t)
  //@ ensures bst(\result)
  //@ ensures forall(y: int, has(\result, y) === (has(t, y) || y === x))
  //@ decreases t
  if (t.kind === "leaf") return { kind: "node", key: x, left: empty(), right: empty() };
  if (x < t.key) return { kind: "node", key: t.key, left: insert(t.left, x), right: t.right };
  return { kind: "node", key: t.key, left: t.left, right: insert(t.right, x) }; // BUG: no `x === t.key` case
}
