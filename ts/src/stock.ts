/**
 * The pure step of `reservations.ts`, kept apart from it: LemmaScript
 * cannot translate a file with `await` in it, so what it proves has to
 * live in a module of its own.
 */

/** An item in the store: its stock, and a version for compare-and-set. */
export type Item = { stock: number; version: number };

/** The item after its stock changes by `delta`, as one compare-and-set writes it. */
export function adjusted(item: Item, delta: number): Item {
  //@ requires item.stock + delta >= 0
  //@ ensures \result.stock >= 0 && \result.stock === item.stock + delta
  //@ ensures \result.version === item.version + 1
  return { stock: item.stock + delta, version: item.version + 1 };
}
