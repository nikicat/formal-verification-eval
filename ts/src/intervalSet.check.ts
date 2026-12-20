/**
 * The fast-check property of `intervalSet.ts`, over any module with its
 * exports, as `interval_set_prop` in `pbt/properties.rs` and
 * `intervalSetProp` in `go/pbt`: after each operation the ranges are
 * non-empty, sorted, and neither overlap nor touch, and `contains` agrees
 * with a model that keeps every operation, at the probes `a ± 1` and
 * `b ± 1` of every operation so far. `removeRange` is drawn too when the
 * module has it. `intervalSet.test.ts` runs it on the code,
 * `demo/ports.pbt.ts` on the planted bug of `demo/intervalSet.ts`.
 */
import fc from "fast-check";
import type { Range } from "./intervalSet.ts";

export type Impl = {
  insertRange(s: Range[], a: number, b: number): Range[];
  removeRange?(s: Range[], a: number, b: number): Range[];
  contains(s: Range[], x: number): boolean;
};

type Op = { remove: boolean; a: number; b: number };

/** Whether the model holds `x` after `ops`: the last operation that covers it decides. */
function held(ops: Op[], x: number): boolean {
  let v = false;
  for (const { remove, a, b } of ops) if (a <= x && x < b) v = !remove;
  return v;
}

/** The ranges are non-empty, sorted, and neither overlap nor touch. */
function wellFormed(s: Range[]): boolean {
  return s.every((r, i) => r.lo < r.hi && (i + 1 === s.length || r.hi < s[i + 1].lo));
}

/** Operations with ends drawn from `value`. */
export const intervalSetCorrect = (impl: Impl, value: fc.Arbitrary<number>) =>
  fc.property(
    fc.array(fc.record({ remove: impl.removeRange ? fc.boolean() : fc.constant(false), a: value, b: value }), {
      maxLength: 10,
    }),
    (ops) => {
      let s: Range[] = [];
      const done: Op[] = [];
      const probes = new Set<number>();
      for (const op of ops) {
        s = op.remove ? impl.removeRange!(s, op.a, op.b) : impl.insertRange(s, op.a, op.b);
        done.push(op);
        for (const p of [op.a, op.b]) for (const q of [p - 1, p, p + 1]) probes.add(q);
        if (!wellFormed(s)) return false;
        for (const x of probes) if (impl.contains(s, x) !== held(done, x)) return false;
      }
      return true;
    },
  );

/** Ends as a `u32` would hold them, as proptest's and rapid's plain generators draw them. */
export const anyEnd = fc.nat({ max: 2 ** 32 - 1 });

/** Ends below 32: ranges often meet, as the informed generators draw them. */
export const smallEnd = fc.nat({ max: 31 });
