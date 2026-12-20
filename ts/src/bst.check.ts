/**
 * The fast-check property of `bst.ts`, over any module with its exports:
 * after any sequence of inserts the tree is a search tree, and holds the
 * keys a `Set` holds. `bst.test.ts` runs it on the code, `demo/ports.pbt.ts`
 * on the planted bug of `demo/bst.ts`.
 */
import fc from "fast-check";

export type Impl = typeof import("./bst.ts");

/** Keys from `keys`, inserted in order. */
export const bstCorrect = (impl: Impl, keys: fc.Arbitrary<number>) =>
  fc.property(fc.array(keys, { maxLength: 20 }), (xs) => {
    let t = impl.empty();
    const set = new Set<number>();
    for (const x of xs) {
      t = impl.insert(t, x);
      set.add(x);
    }
    if (!impl.bst(t)) return false;
    for (const x of [...set, -1, ...xs.map((x) => x + 1)]) {
      if (impl.contains(t, x) !== set.has(x)) return false;
    }
    return true;
  });

/** Keys as a `u32` would hold them: repeats are rare. */
export const anyKey = fc.nat({ max: 2 ** 32 - 1 });

/** Small keys: repeats are common. */
export const smallKey = fc.nat({ max: 7 });
