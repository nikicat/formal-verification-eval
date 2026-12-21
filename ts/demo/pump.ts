/**
 * A copy of `../src/pump.ts` with a mode-confusion bug: switching modes
 * while a number is half-typed changes the mode but not the unit on the
 * display. Type `5`, press `mode`, then `enter`: the display said mL/h, and
 * 5 is stored as the volume. Unit tests that switch modes only between
 * entries pass.
 *
 * The keypad of an infusion pump, as a UI reducer: the user types a number,
 * and `enter` stores it as the rate (mL/h) or as the volume to infuse (mL),
 * whichever mode the pump is in. `mode` switches between the two. The
 * display shows the typed number, or the stored one, next to its unit.
 *
 * As UI state often does, the state keeps what the display shows (`unit`,
 * `shown`) next to what it is derived from, and each action updates both.
 * The safety property is the one mode confusion breaks: the unit on the
 * display is the unit of the mode the pump is in, so the number the user
 * types goes where the display says it will. `pump.tla.ts` checks it in every
 * reachable state.
 */

export type Mode = "rate" | "volume";

export type State = {
  mode: Mode;
  /** What is being typed, or "" between entries. */
  entry: string;
  rate: number;
  volume: number;
  /** The display: a number and its unit. */
  shown: string;
  unit: string;
};

export type Action = { kind: "digit"; d: number } | { kind: "mode" } | { kind: "enter" } | { kind: "clear" };

/** Entries longer than this are ignored, as a keypad with a short display does. */
export const MAX_DIGITS = 3;

export function unitOf(mode: Mode): string {
  return mode === "rate" ? "mL/h" : "mL";
}

function stored(s: State, mode: Mode): number {
  return mode === "rate" ? s.rate : s.volume;
}

export function initial(): State {
  return { mode: "rate", entry: "", rate: 0, volume: 0, shown: "0", unit: unitOf("rate") };
}

export function step(s: State, a: Action): State {
  switch (a.kind) {
    case "digit": {
      if (s.entry.length >= MAX_DIGITS) return s;
      const entry = s.entry === "0" ? String(a.d) : s.entry + String(a.d);
      return { ...s, entry, shown: entry };
    }
    case "mode": {
      const mode: Mode = s.mode === "rate" ? "volume" : "rate";
      // While a number is being typed, leave the display as it is.
      if (s.entry !== "") return { ...s, mode };
      return { ...s, mode, shown: String(stored(s, mode)), unit: unitOf(mode) };
    }
    case "enter": {
      if (s.entry === "") return s;
      const v = Number(s.entry);
      const next = s.mode === "rate" ? { ...s, rate: v } : { ...s, volume: v };
      return { ...next, entry: "", shown: String(v) };
    }
    case "clear":
      return { ...s, entry: "", shown: String(stored(s, s.mode)) };
  }
}

/** The display shows the unit of the mode the pump is in. */
export function unitMatchesMode(s: State): boolean {
  return s.unit === unitOf(s.mode);
}

/** Between entries, the display shows the stored value of the current mode. */
export function idleShowsStored(s: State): boolean {
  return s.entry !== "" || s.shown === String(stored(s, s.mode));
}
