// The tests of `src/interval_set.rs`, for `insertRange` and `contains`.
import { test } from "node:test";
import assert from "node:assert/strict";
import { contains, insertRange, valid, type Range } from "./intervalSet.ts";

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

test("matches a bitmap on random inserts", () => {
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
      s = insertRange(s, a, b);
      for (let x = a; x < b; x++) bits[x] = true;
      assert.ok(valid(s), JSON.stringify(s));
      for (let x = 0; x < 64; x++) assert.equal(contains(s, x), bits[x], `x = ${x}`);
    }
  }
});
