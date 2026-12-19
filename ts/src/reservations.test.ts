import { test } from "node:test";
import fc from "fast-check";
import * as impl from "./reservations.ts";
import { property } from "./reservations.check.ts";

test("stock is conserved under every order of the awaits fast-check tries", async () => {
  await fc.assert(property(impl), { numRuns: 2000 });
});

test("the tla-ts model and the code agree, step for step", async () => {
  const { conforms } = await import("./reservations.conformance.ts");
  await fc.assert(conforms(impl, new URL("./reservations.tla.ts", import.meta.url).href), { numRuns: 1000 });
});
