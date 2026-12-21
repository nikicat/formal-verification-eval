/**
 * A tla-ts model of the pump's keypad (`pump.ts`): every sequence of key
 * presses through the real reducer, with digits 0 and 1 and entries of
 * up to 2 digits, so that the state space stays small: it is the product
 * of the entry, both stored values and the mode. In each reachable state the display must show the unit
 * of the mode the pump is in (`unitMatchesMode`) and, between entries, the
 * value that mode stores (`idleShowsStored`).
 *
 *     npx tla demo/pump.tla.ts
 *
 * The same model as `../src/pump.tla.ts`, of the planted bug: it must fail.
 */
import { idleShowsStored, initial, step, unitMatchesMode as unitOk } from "./pump.ts";

type Digit = 0 | 1;

let s = initial();

export const digit = (d: Digit) => {
  if (s.entry.length >= 2) return;
  s = step(s, { kind: "digit", d });
};
export const mode = () => {
  s = step(s, { kind: "mode" });
};
export const enter = () => {
  s = step(s, { kind: "enter" });
};
export const clear = () => {
  s = step(s, { kind: "clear" });
};

export const unitMatchesMode = () => unitOk(s);
export const displayShowsStored = () => idleShowsStored(s);
