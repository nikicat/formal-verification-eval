// fast-check properties for `arith.ts`, as the proptest properties of the
// Rust versions (`arith.check.ts`; `demo/ports.pbt.ts` runs them on the
// planted bugs), and the number gap.
import { test } from "node:test";
import assert from "node:assert/strict";
import fc from "fast-check";
import * as impl from "./arith.ts";
import { barrettReduceNumber, montgomeryQinv, montgomeryReduceNumber, r32 } from "./arith.ts";
import { barrettCorrect, isqrtCorrect, montgomeryCorrect, oddModulus } from "./arith.check.ts";

const R = r32();

test("isqrt is the integer square root", () => fc.assert(isqrtCorrect(impl)));

// The property against wrong implementations, each of which it must reject.
// A property, like a spec, can be weakened by an edit and still pass on
// correct code; only wrong code shows that it got weaker (EVALUATION.md,
// "Spec drift, measured"). "Always 0" and "one too few" meet r·r ≤ n and
// break only n < (r+1)²; "one too many" breaks only r·r ≤ n.
test("the isqrt property rejects wrong implementations", () => {
  const wrong: [string, (n: number) => number][] = [
    ["always 0", () => 0],
    ["one too few", (n) => Math.max(impl.isqrt(n) - 1, 0)],
    ["one too many", (n) => impl.isqrt(n) + 1],
  ];
  for (const [name, isqrt] of wrong) {
    const out = fc.check(isqrtCorrect({ ...impl, isqrt }), { seed: 1 });
    assert.ok(out.failed, `the isqrt property accepts a wrong isqrt: ${name}`);
  }
});

test("Barrett reduction is x mod q", () => fc.assert(barrettCorrect(impl)));

// The number gap. Dafny proves both `number` reductions, because to
// LemmaScript a `number` is an integer; at run time their products are
// rounded above 2^53. Barrett's estimate has the slack to absorb that;
// Montgomery's does not, and fast-check finds it wrong at once.
test("Barrett reduction in number is still x mod q", () => {
  fc.assert(
    fc.property(fc.integer({ min: 2, max: 2 ** 32 - 1 }), fc.integer({ min: 0, max: 2 ** 32 - 1 }), (q, x) => {
      return barrettReduceNumber(q, Math.floor(2 ** 32 / q), x) === x % q;
    }),
  );
});

test("Montgomery's constant is -1/q mod 2^32", () => {
  fc.assert(fc.property(oddModulus, (q) => (q * impl.montgomeryQinv(q)) % R === R - 1n));
});

test("Montgomery reduction is t / 2^32 mod q", () => fc.assert(montgomeryCorrect(impl, oddModulus)));

// Moduli below 2^20, so that every t below q·2^32 is exact as a number:
// the inputs are not rounded, only the products inside.
const smallOddModulus = fc.bigInt({ min: 1n, max: 2n ** 19n - 1n }).map((k) => 2n * k + 1n);

test("Montgomery reduction in number is wrong for some input (expected)", () => {
  const out = fc.check(
    fc.property(
      smallOddModulus.chain((q) => fc.tuple(fc.constant(q), fc.bigInt({ min: 0n, max: q * R - 1n }))),
      ([q, t]) => {
        const r = montgomeryReduceNumber(Number(q), Number(montgomeryQinv(q)), Number(t));
        return 0 <= r && r < Number(q) && (BigInt(r) * R - t) % q === 0n;
      },
    ),
  );
  assert.ok(out.failed, "montgomeryReduceNumber passed every case");
});
