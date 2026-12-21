/**
 * The planted bugs of `demo/arith.ts`, `demo/bst.ts`, `demo/intervalSet.ts`
 * and `demo/pump.ts` against the properties of `src/arith.check.ts`,
 * `src/bst.check.ts`, `src/intervalSet.check.ts` and `src/pump.check.ts`:
 * 20 runs of 100 cases each (10 000 for the interval set, as for proptest
 * and rapid), and how many runs find the bug. Three bugs
 * run twice, as in the Rust versions: Montgomery's with moduli drawn
 * uniformly and with the NTT's moduli only, as an informed generator might
 * draw them; the BST's with keys over all of `u32` and with small keys;
 * the interval set's with ends over all of `u32` and below 32.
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
import * as buggySet from "./intervalSet.ts";
import { anyEnd, intervalSetCorrect, smallEnd } from "../src/intervalSet.check.ts";
import * as buggyPump from "./pump.ts";
import { featureTests, pumpCorrect } from "../src/pump.check.ts";
import { blindBarrett, blindBst, blindIntervalSet, blindIsqrt, blindMontgomery, blindPump } from "../src/blind.check.ts";

const RUNS = 20;

function runs(name: string, property: () => fc.IProperty<unknown>, numRuns = 100): number {
  let found = 0;
  const cases: number[] = [];
  let example = "";
  for (let i = 0; i < RUNS; i++) {
    const out = fc.check(property(), { numRuns });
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
const setAny = runs("interval set, touching ranges not merged, any u32 ends", () => intervalSetCorrect(buggySet, anyEnd), 10_000);
const setSmall = runs("interval set, touching ranges not merged, ends below 32", () => intervalSetCorrect(buggySet, smallEnd), 10_000);
const pump = runs("pump, the mode key in the middle of an entry", () => pumpCorrect(buggyPump));
const pumpFeatures = featureTests(buggyPump);
console.log(`pump: the feature tests ${pumpFeatures.length ? `fail: ${pumpFeatures.join(", ")}` : "all pass"}`);

// The blind properties (task Tgar6), written from the specs alone by an
// agent that saw neither the bugs nor the generators above, with the same
// budgets. Reported, not checked.
runs("blind: isqrt", () => blindIsqrt(buggy));
runs("blind: Barrett", () => blindBarrett(buggy));
runs("blind: Montgomery", () => blindMontgomery(buggy));
runs("blind: BST", () => blindBst(buggyBst));
runs("blind: interval set", () => blindIntervalSet(buggySet), 10_000);
runs("blind: pump", () => blindPump(buggyPump));

// fast-check's generators favour small values and repeats, so even over
// all of u32 the BST's and the interval set's bugs are often found: those
// counts are reported, not checked.
void bstAny;
void setAny;
const expected = hang === RUNS && barrett === RUNS && uniform === RUNS && informed === 0 && bstSmall === RUNS && setSmall === RUNS &&
  pump === RUNS && pumpFeatures.length === 0;
if (!expected) process.exit(1);
