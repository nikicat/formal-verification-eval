import { test } from "node:test";
import fc from "fast-check";
import * as impl from "./reservations.ts";
import { property } from "./reservations.check.ts";

test("stock is conserved under every order of the awaits fast-check tries", async () => {
  await fc.assert(property(impl), { numRuns: 2000 });
});
