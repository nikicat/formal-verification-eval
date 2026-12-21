// The tests of `src/interval_set.rs`.
import { test } from "node:test";
import assert from "node:assert/strict";
import fc from "fast-check";
import * as impl from "./intervalSet.ts";
import { contains, insertRange, removeRange, valid, type Range } from "./intervalSet.ts";
import { anyEnd, intervalSetCorrect, smallEnd } from "./intervalSet.check.ts";

test("insert and contains", () => {
  let s: Range[] = [];
  s = insertRange(s, 10, 20);
  s = insertRange(s, 30, 40);
  assert.ok(contains(s, 10) && contains(s, 19) && !contains(s, 20) && !contains(s, 9));
  assert.ok(!contains(s, 25) && contains(s, 30));
  // Overlapping both: one range.
  s = insertRange(s, 15, 35);
  assert.deepEqual(s, [{ lo: 10, hi: 40 }]);
  // Touching: merged, not kept side by side.
  s = insertRange(s, 40, 45);
  s = insertRange(s, 5, 10);
  assert.deepEqual(s, [{ lo: 5, hi: 45 }]);
  // Empty ranges are ignored.
  s = insertRange(s, 50, 50);
  s = insertRange(s, 60, 55);
  assert.deepEqual(s, [{ lo: 5, hi: 45 }]);
});

test("remove", () => {
  let s: Range[] = [];
  s = insertRange(s, 10, 20);
  s = insertRange(s, 30, 40);
  // Inside one range: it splits.
  s = removeRange(s, 12, 15);
  assert.deepEqual(s, [{ lo: 10, hi: 12 }, { lo: 15, hi: 20 }, { lo: 30, hi: 40 }]);
  // Across ranges: trims the ends, drops what is between.
  s = removeRange(s, 18, 35);
  assert.deepEqual(s, [{ lo: 10, hi: 12 }, { lo: 15, hi: 18 }, { lo: 35, hi: 40 }]);
  // Touching, not overlapping: nothing changes.
  s = removeRange(s, 12, 15);
  s = removeRange(s, 40, 50);
  s = removeRange(s, 0, 10);
  assert.deepEqual(s, [{ lo: 10, hi: 12 }, { lo: 15, hi: 18 }, { lo: 35, hi: 40 }]);
  // Empty ranges remove nothing; everything removes everything.
  s = removeRange(s, 37, 37);
  s = removeRange(s, 39, 36);
  assert.equal(s.length, 3);
  s = removeRange(s, 0, 2 ** 32 - 1);
  assert.deepEqual(s, []);
});

test("matches a bitmap on random inserts and removes", () => {
  let seed = 12345;
  const next = (m: number) => {
    seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
    return (seed >>> 16) % m;
  };
  for (let round = 0; round < 200; round++) {
    let s: Range[] = [];
    const bits = new Array<boolean>(64).fill(false);
    for (let step = 0; step < 12; step++) {
      const a = next(64);
      const b = next(64);
      const insert = next(3) !== 0;
      s = insert ? insertRange(s, a, b) : removeRange(s, a, b);
      for (let x = a; x < b; x++) bits[x] = insert;
      assert.ok(valid(s), JSON.stringify(s));
      for (let x = 0; x < 64; x++) assert.equal(contains(s, x), bits[x], `x = ${x}`);
    }
  }
});

test("the fast-check property, with both generators", () => {
  fc.assert(intervalSetCorrect(impl, anyEnd), { numRuns: 1000 });
  fc.assert(intervalSetCorrect(impl, smallEnd), { numRuns: 1000 });
});

// The number gap (task Tkayqc). The proofs take every `number` to be an
// integer. At run time, NaN slips past `a >= b` and wipes the set out;
// 2**53 + 1 rounds to 2**53, so the range is silently empty. The guard
// (`lsc guard`) checks `safeInt(a) && safeInt(b)` and rejects them.
test("NaN breaks the unguarded set; the guard rejects it", async () => {
  const guarded = await import("./intervalSet.guarded.ts");
  const s = insertRange([], 0, 3);
  assert.ok(!valid(insertRange(s, NaN, 5)));
  for (const [a, b] of [[NaN, 5], [0.5, 1.5], [2 ** 53, 2 ** 53 + 1]]) {
    assert.throws(() => guarded.insertRange(s, a, b), /safeInt\(a\) && safeInt\(b\)/);
  }
  assert.deepEqual(guarded.insertRange(s, 5, 7), [{ lo: 0, hi: 3 }, { lo: 5, hi: 7 }]);
});
