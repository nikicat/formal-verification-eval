// What `blind.check.ts` was given (task Tgar6): `bounded`, and the types of
// the modules under test. Its sandbox had stubs of these modules, with
// signatures only; here they are the real ones.
export { bounded } from "./arith.check.ts";

export type ArithImpl = typeof import("./arith.ts");
export type BstImpl = typeof import("./bst.ts");
export type IntervalSetImpl = typeof import("./intervalSet.ts");
export type PumpImpl = typeof import("./pump.ts");
