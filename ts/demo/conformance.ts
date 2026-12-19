/**
 * Plants each bug of the reservation demo on one side only, in the code
 * or in the model, and checks that the conformance property
 * (src/reservations.conformance.ts) catches the drift; with the bug on
 * both sides, the two must agree again.
 *
 *   node demo/conformance.ts
 */
import fc from "fast-check";
import * as src from "../src/reservations.ts";
import type { Impl } from "../src/reservations.check.ts";
import { conforms } from "../src/reservations.conformance.ts";

const model = (path: string) => new URL(path, import.meta.url).href;
let wrong = 0;
for (const b of ["lostUpdate", "reservationFirst", "noCompensation"]) {
  const bug: Impl = await import(`./reservations.${b}.ts`);
  const cases: [string, Impl, string, boolean][] = [
    ["code only", bug, "../src/reservations.tla.ts", false],
    ["model only", src, `./reservations.${b}.tla.ts`, false],
    ["both", bug, `./reservations.${b}.tla.ts`, true],
  ];
  for (const [where, impl, path, agree] of cases) {
    const out = await fc.check(conforms(impl, model(path)), { numRuns: 1000 });
    const why = out.failed ? String(out.errorInstance instanceof Error ? out.errorInstance.message : out.errorInstance) : "";
    console.log(`${b}, ${where}: ${out.failed ? `differ after ${out.numRuns} walks: ${why}` : "agree"}`);
    if (out.failed === agree) wrong++;
  }
}
process.exit(wrong ? 1 : 0);
