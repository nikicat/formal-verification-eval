/**
 * Runs the property of src/reservations.check.ts against each planted
 * bug, 20 times with a fresh seed, with the scheduler and with the calls
 * run one after another, and prints how often it failed and after how many
 * cases, with the shortest counterexample.
 *
 *   node demo/reservations.ts
 */
import fc from "fast-check";
import { property, type Impl } from "../src/reservations.check.ts";
import * as lostUpdate from "./reservations.lostUpdate.ts";
import * as reservationFirst from "./reservations.reservationFirst.ts";
import * as noCompensation from "./reservations.noCompensation.ts";

const bugs: [string, Impl][] = [
  ["lostUpdate", lostUpdate],
  ["reservationFirst", reservationFirst],
  ["noCompensation", noCompensation],
];
const RUNS = 20;
const CASES = 10_000;

let missed = 0;
for (const [mode, concurrent] of [["scheduler", true], ["sequential", false]] as const) {
  console.log(`-- ${mode}`);
  for (const [name, impl] of bugs) {
    const cases: number[] = [];
    let example = "";
    for (let r = 0; r < RUNS; r++) {
      const out = await fc.check(property(impl, concurrent), { numRuns: CASES });
      if (out.failed) {
        cases.push(out.numRuns);
        const why = out.errorInstance instanceof Error ? out.errorInstance.message : String(out.errorInstance);
        if (!example || why.length < example.length) example = why;
      }
    }
    cases.sort((a, b) => a - b);
    const median = cases.length ? cases[cases.length >> 1] : 0;
    console.log(`${name}: found in ${cases.length}/${RUNS} runs` + (cases.length ? `, median ${median} cases; e.g. ${example}` : ""));
    // The scheduler must find every bug; sequential runs are the baseline.
    if (concurrent && cases.length === 0) missed++;
  }
}
process.exit(missed ? 1 : 0);
