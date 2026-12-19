/**
 * Ties `reservations.tla.ts` to `reservations.ts`: the model and the code
 * must agree, step for step.
 *
 * The model is plain TypeScript, so it can run here as well as in tla-ts.
 * A walk takes random enabled actions of the model, and drives the real
 * handlers in lockstep:
 * - `startReserve(p, …)` and `startCancel(p, …)` start handler `p` for
 *   real;
 * - every real store or payment call waits until the model takes the
 *   matching step, `step(p)` or `hold(p, declined)`, and then takes effect.
 *
 * After every action the two must agree: the stock, its version and the
 * reservations, and for each handler, whether it is running, which call it
 * waits in, and whether it is done. The call each model state waits in is
 * given by `waitsIn`, the refinement mapping, which is written by hand
 * like the model.
 *
 * A change to only one of the two files makes them disagree, which is how
 * the model's drift from the code is caught.
 */
import fc from "fast-check";
import { MemoryStore, type Payments, type Store } from "./reservations.ts";
import type { Impl } from "./reservations.check.ts";

type Proc = 0 | 1 | 2;
const PROCS: Proc[] = [0, 1, 2];
const IDS = ["r1", "r2"] as const;
const SKU = "a";

/** What a model exports (see `reservations.tla.ts`). */
type Model = {
  startReserve(p: Proc, r: (typeof IDS)[number], q: 1 | 2): void;
  startCancel(p: Proc, r: (typeof IDS)[number]): void;
  step(p: Proc): void;
  hold(p: Proc, declined: boolean): void;
  snapshot(): { stock: number; version: number; held: Record<string, number>; pc: string[] };
};

/** The real call a handler makes in each waiting state of the model. */
const waitsIn: Record<string, Call["kind"]> = {
  "take.get": "getItem", "undo.get": "getItem", "give.get": "getItem",
  "take.put": "putItemIf", "undo.put": "putItemIf", "give.put": "putItemIf",
  add: "addReservation",
  "cancel.take": "takeReservation", drop: "takeReservation", undrop: "takeReservation",
  hold: "hold",
};

type Call = {
  kind: "getItem" | "putItemIf" | "addReservation" | "takeReservation" | "hold";
  go: (declined?: boolean) => void;
};

/** The real handlers, each of whose calls waits for the driver's go. */
class Lockstep {
  real = new MemoryStore();
  waiting: (Call | undefined)[] = [undefined, undefined, undefined];
  started = [false, false, false];
  done = [false, false, false];

  constructor(start: number) {
    this.real.items.set(SKU, { stock: start, version: 0 });
  }

  /** A call of handler `p` that takes effect only when the driver says go. */
  private gate<A extends unknown[], T>(p: Proc, kind: Call["kind"], f: (...a: A) => Promise<T>) {
    return (...a: A) =>
      new Promise<T>((resolve, reject) => {
        this.waiting[p] = {
          kind,
          go: (declined) => {
            this.waiting[p] = undefined;
            if (declined) reject(new Error("payment declined"));
            else f(...a).then(resolve, reject);
          },
        };
      });
  }

  store(p: Proc): Store {
    const r = this.real;
    return {
      getItem: this.gate(p, "getItem", r.getItem.bind(r)),
      putItemIf: this.gate(p, "putItemIf", r.putItemIf.bind(r)),
      addReservation: this.gate(p, "addReservation", r.addReservation.bind(r)),
      takeReservation: this.gate(p, "takeReservation", r.takeReservation.bind(r)),
    };
  }

  payments(p: Proc): Payments {
    return { hold: this.gate(p, "hold", async () => {}) };
  }

  start(p: Proc, run: Promise<unknown>) {
    this.started[p] = true;
    run.catch(() => {}).finally(() => (this.done[p] = true));
  }
}

/** Lets every handler run until it waits in its next call, or ends. */
const settle = () => new Promise((r) => setImmediate(r));

/** Null if the model and the code agree, else how they differ. */
function differ(m: ReturnType<Model["snapshot"]>, l: Lockstep): string | null {
  const item = l.real.items.get(SKU)!;
  if (item.stock !== m.stock || item.version !== m.version)
    return `the item is ${JSON.stringify(item)} in the code, stock ${m.stock} version ${m.version} in the model`;
  for (const r of IDS) {
    const real = l.real.reservations.get(r)?.qty ?? 0;
    if (real !== m.held[r]) return `${r} holds ${real} in the code, ${m.held[r]} in the model`;
  }
  for (const p of PROCS) {
    const pc = m.pc[p];
    const code = !l.started[p] ? "idle" : l.done[p] ? "done" : (l.waiting[p]?.kind ?? "running");
    const model = pc === "idle" || pc === "done" ? pc : (waitsIn[pc] ?? `unmapped state ${pc}`);
    if (code !== model) return `handler ${p} is ${code} in the code, ${model} (${pc}) in the model`;
  }
  return null;
}

type Action = { label: string; model: (m: Model) => void; code: (l: Lockstep) => void };

function enabled(impl: Impl, m: Model): Action[] {
  const { pc } = m.snapshot();
  const out: Action[] = [];
  for (const p of PROCS) {
    if (pc[p] === "idle") {
      for (const r of IDS) {
        for (const q of [1, 2] as const)
          out.push({
            label: `startReserve(${p}, ${r}, ${q})`,
            model: (m) => m.startReserve(p, r, q),
            code: (l) => l.start(p, impl.reserve(l.store(p), l.payments(p), r, SKU, q)),
          });
        out.push({
          label: `startCancel(${p}, ${r})`,
          model: (m) => m.startCancel(p, r),
          code: (l) => l.start(p, impl.cancel(l.store(p), r)),
        });
      }
    } else if (pc[p] === "hold") {
      for (const declined of [false, true])
        out.push({
          label: `hold(${p}, ${declined})`,
          model: (m) => m.hold(p, declined),
          code: (l) => l.waiting[p]?.go(declined),
        });
    } else if (pc[p] !== "done") {
      out.push({ label: `step(${p})`, model: (m) => m.step(p), code: (l) => l.waiting[p]?.go() });
    }
  }
  return out;
}

let fresh = 0;
/** A new instance of the model module, with its state at the start. */
const load = (url: string): Promise<Model> => import(`${url}?walk=${fresh++}`);

/** The property: every walk of the model at `modelUrl` is matched by `impl`. */
export const conforms = (impl: Impl, modelUrl: string, start = 1) =>
  fc.asyncProperty(fc.array(fc.nat(), { maxLength: 40 }), async (choices) => {
    const m = await load(modelUrl);
    const l = new Lockstep(start);
    const trace: string[] = [];
    for (const c of choices) {
      const actions = enabled(impl, m);
      if (actions.length === 0) break;
      const a = actions[c % actions.length];
      trace.push(a.label);
      a.model(m);
      a.code(l);
      await settle();
      const why = differ(m.snapshot(), l);
      if (why !== null) throw new Error(`after ${trace.join(", ")}: ${why}`);
    }
  });
