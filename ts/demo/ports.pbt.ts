/**
 * The planted bugs of `demo/arith.ts`, `demo/bst.ts` and `demo/pump.ts`
 * against the properties of `src/arith.check.ts`, `src/bst.check.ts` and
 * `src/pump.check.ts`: 20 runs of
 * 100 cases each, and how many runs find the bug. Two bugs run twice, as
 * in the Rust versions: Montgomery's with moduli drawn uniformly and with
 * the NTT's moduli only, as an informed generator might draw them; the
 * BST's with keys over all of `u32` and with small keys.
 *
 *     node demo/ports.pbt.ts
 *
 * Exits non-zero unless the results are the expected ones (below).
 */
import fc from "fast-check";
import * as buggy from "./arith.ts";
import * as buggyBst from "./bst.ts";
import { barrettCorrect, isqrtCorrect, montgomeryCorrect, nttModulus, oddModulus } from "../src/arith.check.ts";
import { anyKey, bstCorrect, smallKey } from "../src/bst.check.ts";
import * as buggyPump from "./pump.ts";
import { featureTests, pumpCorrect } from "../src/pump.check.ts";

const RUNS = 20;

function runs(name: string, property: () => fc.IProperty<unknown>): number {
  let found = 0;
  const cases: number[] = [];
  let example = "";
  for (let i = 0; i < RUNS; i++) {
    const out = fc.check(property());
    if (out.failed) {
      found++;
      cases.push(out.numRuns);
      example ||= `${JSON.stringify(out.counterexample, (_, v) => (typeof v === "bigint" ? `${v}n` : v))}${out.errorInstance ? ` (${String(out.errorInstance).slice(0, 48)})` : ""}`;
    }
  }
  cases.sort((a, b) => a - b);
  const median = cases.length ? `, median ${cases[Math.floor(cases.length / 2)]} cases` : "";
  console.log(`${name}: found in ${found} of ${RUNS} runs${median}${example ? `; e.g. ${example}` : ""}`);
  return found;
}

const hang = runs("isqrt, midpoint rounded down (a hang)", () => isqrtCorrect(buggy));
const barrett = runs("Barrett, m rounded up", () => barrettCorrect(buggy));
const uniform = runs("Montgomery, three Newton steps, uniform moduli", () => montgomeryCorrect(buggy, oddModulus));
const informed = runs("Montgomery, three Newton steps, NTT moduli", () => montgomeryCorrect(buggy, nttModulus));
const bstAny = runs("BST, a duplicate goes right, any u32 keys", () => bstCorrect(buggyBst, anyKey));
const bstSmall = runs("BST, a duplicate goes right, small keys", () => bstCorrect(buggyBst, smallKey));
const pump = runs("pump, the mode key in the middle of an entry", () => pumpCorrect(buggyPump));
const pumpFeatures = featureTests(buggyPump);
console.log(`pump: the feature tests ${pumpFeatures.length ? `fail: ${pumpFeatures.join(", ")}` : "all pass"}`);

// fast-check's generators favour small values and repeats, so even over
// all of u32 the BST's bug is often found: that count is reported, not
// checked.
void bstAny;
const expected = hang === RUNS && barrett === RUNS && uniform === RUNS && informed === 0 && bstSmall === RUNS &&
  pump === RUNS && pumpFeatures.length === 0;
if (!expected) process.exit(1);
