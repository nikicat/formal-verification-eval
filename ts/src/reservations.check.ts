/**
 * The concurrency property of `reservations.ts`, for fast-check's scheduler.
 *
 * A scenario is a few items with some stock, and a batch of `reserve` and
 * `cancel` calls started together. Every store call and every payment is
 * wrapped by the scheduler, so fast-check decides the order in which the
 * calls take effect and the order in which the handlers' `await`s return.
 * Once all of them have settled, the stock must be conserved and never
 * negative.
 */
import fc from "fast-check";
import type { Payments, Reservation, Store } from "./reservations.ts";

/** What a version of `reservations.ts` exports. */
export type Impl = {
  reserve(store: Store, payments: Payments, id: string, sku: string, qty: number): Promise<boolean>;
  cancel(store: Store, id: string): Promise<boolean>;
  MemoryStore: new () => Store & {
    items: Map<string, { stock: number; version: number }>;
    reservations: Map<string, Reservation>;
  };
};

const sku = fc.constantFrom("a", "b");
const id = fc.constantFrom("r1", "r2", "r3");
const op = fc.oneof(
  fc.record({ kind: fc.constant("reserve" as const), id, sku, qty: fc.integer({ min: 1, max: 2 }), declined: fc.boolean() }),
  fc.record({ kind: fc.constant("cancel" as const), id }),
);

export const scenario = fc.record({
  stock: fc.record({ a: fc.integer({ min: 0, max: 3 }), b: fc.integer({ min: 0, max: 3 }) }),
  // Run first, one at a time: reservations that the batch can then cancel.
  before: fc.array(op, { maxLength: 3 }),
  // Then started together, interleaved by the scheduler.
  batch: fc.array(op, { minLength: 1, maxLength: 4 }),
});

type Op = typeof op extends fc.Arbitrary<infer T> ? T : never;

/**
 * Wraps `f` so that the scheduler decides both when the call takes effect
 * and when its result comes back, as with a database call. (fast-check's
 * `scheduleFunction` runs the call at once and delays only its result, so
 * every write would take effect in the order the handlers made them.)
 */
function atomic<A extends unknown[], T>(s: fc.Scheduler, name: string, f: (...a: A) => Promise<T>) {
  return async (...a: A): Promise<T> => {
    const call = `${name}(${a.map((x) => JSON.stringify(x)).join(", ")})`;
    await s.schedule(Promise.resolve(), `${call} takes effect`);
    const result = await f(...a);
    return s.schedule(Promise.resolve(result), `${call} returns ${JSON.stringify(result)}`);
  };
}

/** The store, with every call scheduled by `s`. */
function scheduled(s: fc.Scheduler, store: Store): Store {
  return {
    getItem: atomic(s, "getItem", store.getItem.bind(store)),
    putItemIf: atomic(s, "putItemIf", store.putItemIf.bind(store)),
    addReservation: atomic(s, "addReservation", store.addReservation.bind(store)),
    takeReservation: atomic(s, "takeReservation", store.takeReservation.bind(store)),
  };
}

const declined = new Error("payment declined");

function run(impl: Impl, store: Store, payments: (o: Op) => Payments, o: Op): Promise<unknown> {
  return o.kind === "reserve"
    ? impl.reserve(store, payments(o), o.id, o.sku, o.qty)
    : impl.cancel(store, o.id);
}

/** Null if the stock is conserved and never negative, else what went wrong. */
function broken(impl: Impl, real: InstanceType<Impl["MemoryStore"]>, stock: Record<string, number>): string | null {
  for (const [k, start] of Object.entries(stock)) {
    const left = real.items.get(k)!.stock;
    let held = 0;
    for (const r of real.reservations.values()) if (r.sku === k) held += r.qty;
    if (left < 0) return `${k}: stock ${left}`;
    if (left + held !== start) return `${k}: started with ${start}, now ${left} in stock + ${held} reserved`;
  }
  return null;
}

/**
 * With `concurrent` false, the batch runs one call after another, as in an
 * ordinary test: the baseline for what the scheduler adds.
 */
export const property = (impl: Impl, concurrent = true) =>
  fc.asyncProperty(fc.scheduler(), scenario, async (s, { stock, before, batch }) => {
    const real = new impl.MemoryStore();
    for (const [k, n] of Object.entries(stock)) real.items.set(k, { stock: n, version: 0 });
    const plain = (o: Op): Payments => ({
      hold: async () => {
        if (o.kind === "reserve" && o.declined) throw declined;
      },
    });
    for (const o of before) await run(impl, real, plain, o).catch(() => {});

    if (concurrent) {
      const store = scheduled(s, real);
      const payments = (o: Op): Payments => ({ hold: atomic(s, "hold", plain(o).hold) });
      const running = batch.map((o) => run(impl, store, payments, o).catch(() => {}));
      await s.waitIdle();
      await Promise.all(running);
    } else {
      for (const o of batch) await run(impl, real, plain, o).catch(() => {});
    }
    const why = broken(impl, real, stock);
    if (why !== null) throw new Error(why);
  });
