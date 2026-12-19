// PLANTED BUG (reservationFirst): the reservation is written before the stock is taken.
// The model of demo/reservations.reservationFirst.ts: expected to fail.
/**
 * A tla-ts model of `reservations.ts`, for three concurrent handlers.
 *
 * tla-ts skips async functions ("tla-ts calls no reserve: it is async"),
 * so this is a transcription, not the code: each handler is a state
 * machine with one step per `await` of `reservations.ts`, and `step(p)`
 * runs handler `p`'s next step. The checker tries every order of those
 * steps, every handler kind, id and quantity, and every payment outcome,
 * and checks the invariants in every state it reaches. Keep it in step
 * with `reservations.ts` by hand: nothing checks that they agree.
 *
 *   npx tla src/reservations.tla.ts
 */

type Proc = 0 | 1 | 2;
type Id = "r1" | "r2";
type Qty = 1 | 2;
const START = 1;

// The store: one item, and the reservations (of that item) by id.
let stock = START;
let version = 0;
let held: Record<Id, number> = { r1: 0, r2: 0 }; // 0: no reservation

// Each handler's program counter and locals.
type Pc =
  | "idle"
  // reserve: adjust(-qty), hold, addReservation; or adjust(+qty) to undo
  | "take.get" | "take.put" | "hold" | "add" | "undo.get" | "undo.put" | "drop" | "undrop"
  // cancel: takeReservation, then adjust(+qty)
  | "cancel.take" | "give.get" | "give.put"
  | "done";
let pc: Pc[] = ["idle", "idle", "idle"];
let id: Id[] = ["r1", "r1", "r1"];
let qty: number[] = [0, 0, 0];
let seenStock: number[] = [0, 0, 0];
let seenVersion: number[] = [0, 0, 0];

const set = <T>(a: T[], p: Proc, v: T): T[] => a.map((x, i) => (i === p ? v : x));

export const startReserve = (p: Proc, r: Id, q: Qty) => {
  if (pc[p] !== "idle") return;
  id = set(id, p, r);
  qty = set(qty, p, q);
  pc = set(pc, p, "add"); // BUG: before the stock is taken
};

export const startCancel = (p: Proc, r: Id) => {
  if (pc[p] !== "idle") return;
  id = set(id, p, r);
  pc = set(pc, p, "cancel.take");
};

/** `await store.getItem(sku)`: remember what was read. */
const read = (p: Proc, next: Pc) => {
  seenStock = set(seenStock, p, stock);
  seenVersion = set(seenVersion, p, version);
  pc = set(pc, p, next);
};

/** `await store.putItemIf(sku, seen version, adjusted(seen, delta))`, retried on conflict. */
const casPut = (p: Proc, delta: number, retry: Pc, next: Pc) => {
  if (version !== seenVersion[p]) {
    pc = set(pc, p, retry);
    return;
  }
  stock = seenStock[p] + delta;
  version = version + 1;
  pc = set(pc, p, next);
};

export const step = (p: Proc) => {
  const at = pc[p];
  if (at === "take.get") {
    read(p, stock - qty[p] < 0 ? "drop" : "take.put"); // not enough stock: take the reservation back
  } else if (at === "take.put") {
    casPut(p, -qty[p], "take.get", "hold");
  } else if (at === "drop") {
    held = { ...held, [id[p]]: 0 };
    pc = set(pc, p, "done");
  } else if (at === "undrop") {
    held = { ...held, [id[p]]: 0 };
    pc = set(pc, p, "undo.get");
  } else if (at === "add") {
    if (held[id[p]] === 0) {
      held = { ...held, [id[p]]: qty[p] };
      pc = set(pc, p, "take.get");
    } else {
      pc = set(pc, p, "done"); // id taken
    }
  } else if (at === "undo.get") {
    read(p, "undo.put");
  } else if (at === "undo.put") {
    casPut(p, qty[p], "undo.get", "done");
  } else if (at === "cancel.take") {
    const q = held[id[p]];
    held = { ...held, [id[p]]: 0 };
    qty = set(qty, p, q);
    pc = set(pc, p, q === 0 ? "done" : "give.get");
  } else if (at === "give.get") {
    read(p, "give.put");
  } else if (at === "give.put") {
    casPut(p, qty[p], "give.get", "done");
  }
};

/** `await payments.hold(id, qty)`: it succeeds, or it is declined. */
export const hold = (p: Proc, declined: boolean) => {
  if (pc[p] !== "hold") return;
  pc = set(pc, p, declined ? "undrop" : "done");
};

const quiet = () => pc.every((x) => x === "idle" || x === "done");

export const neverNegative = () => stock >= 0;

/** Once no handler is running, the stock and the reservations add up to what there was. */
export const conserved = () => !quiet() || stock + held.r1 + held.r2 === START;

/** The model's state, for the conformance test (not an action or invariant). */
export const snapshot = () => ({ stock, version, held: { ...held }, pc: [...pc], qty: [...qty], id: [...id] });
