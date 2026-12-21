// Tests of the pump's keypad (`pump.ts`): the feature tests a reducer
// usually gets, and the fast-check property (both in `pump.check.ts`). The
// feature tests pass on the planted bug of `demo/pump.ts` too, since none
// switches modes in the middle of an entry; the property and the tla-ts
// model (`pump.tla.ts`) catch it (`demo/ports.pbt.ts`, `make ts-demo-check`).
import { test } from "node:test";
import assert from "node:assert/strict";
import fc from "fast-check";
import * as impl from "./pump.ts";
import { featureTests, pumpCorrect } from "./pump.check.ts";

test("the feature tests pass", () => assert.deepEqual(featureTests(impl), []));

test("the display always shows the unit of the mode", () => fc.assert(pumpCorrect(impl)));
