/**
 * The fast-check property of `pump.ts`, over any module with its exports:
 * after every key press of a random sequence, the display shows the unit
 * of the mode the pump is in, and between entries the value that mode
 * stores. `pump.test.ts` runs it on the code, `demo/ports.pbt.ts` on the
 * planted bug of `demo/pump.ts`.
 */
import fc from "fast-check";
import type { Action, State } from "./pump.ts";

export type Impl = {
  initial(): State;
  step(s: State, a: Action): State;
  unitMatchesMode(s: State): boolean;
  idleShowsStored(s: State): boolean;
};

export const action: fc.Arbitrary<Action> = fc.oneof(
  fc.record({ kind: fc.constant("digit" as const), d: fc.integer({ min: 0, max: 9 }) }),
  fc.constant({ kind: "mode" as const }),
  fc.constant({ kind: "enter" as const }),
  fc.constant({ kind: "clear" as const }),
);

export const pumpCorrect = (impl: Impl) =>
  fc.property(fc.array(action, { maxLength: 20 }), (actions) => {
    let s = impl.initial();
    for (const a of actions) {
      s = impl.step(s, a);
      if (!impl.unitMatchesMode(s) || !impl.idleShowsStored(s)) return false;
    }
    return true;
  });

const digits = (n: string): Action[] => [...n].map((c) => ({ kind: "digit", d: Number(c) }));

/**
 * The feature tests a reducer usually gets, one scenario per feature, none
 * switching modes in the middle of an entry. Returns the names of those
 * that fail.
 */
export function featureTests(impl: Impl): string[] {
  const press = (...actions: Action[]) => actions.reduce(impl.step, impl.initial());
  const failed: string[] = [];
  const check = (name: string, ok: boolean) => {
    if (!ok) failed.push(name);
  };
  let s = press(...digits("125"), { kind: "enter" });
  check("typing and entering sets the rate", s.rate === 125 && s.shown === "125" && s.unit === "mL/h");
  s = press({ kind: "mode" }, ...digits("50"), { kind: "enter" });
  check("the mode key switches to the volume", s.volume === 50 && s.shown === "50" && s.unit === "mL");
  s = impl.step(s, { kind: "mode" });
  check("and back to the rate", s.shown === "0" && s.unit === "mL/h");
  s = press(...digits("12"), { kind: "enter" }, ...digits("9"), { kind: "clear" });
  check("clear drops the entry", s.rate === 12 && s.shown === "12" && s.entry === "");
  s = press(...digits("12345"), { kind: "enter" });
  check("entries are at most three digits", s.rate === 123);
  return failed;
}
