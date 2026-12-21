// The blind properties (`blind.check.ts`, task Tgar6) hold on the code.
import { test } from "node:test";
import fc from "fast-check";
import * as arith from "./arith.ts";
import * as bst from "./bst.ts";
import * as intervalSet from "./intervalSet.ts";
import * as pump from "./pump.ts";
import { blindBarrett, blindBst, blindIntervalSet, blindIsqrt, blindMontgomery, blindPump } from "./blind.check.ts";

const props = { blindIsqrt: () => blindIsqrt(arith), blindBarrett: () => blindBarrett(arith),
  blindMontgomery: () => blindMontgomery(arith), blindIntervalSet: () => blindIntervalSet(intervalSet),
  blindBst: () => blindBst(bst), blindPump: () => blindPump(pump) };
for (const [name, p] of Object.entries(props)) test(name, () => fc.assert(p(), { numRuns: 1000 }));
