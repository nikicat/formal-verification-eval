// PLANTED BUG (reservationFirst): the reservation is written before the stock is taken: right in sequence, wrong when a cancel runs in between.
// A copy of src/reservations.ts for the demo: expected to fail.
/**
 * Stock reservations over an async key-value store, the way a service
 * handler is usually written: every store or payment call is an `await`,
 * and other handlers run while one is suspended there.
 *
 * Two rules keep the shared entities consistent:
 * - the stock of an item changes only by a compare-and-set on its
 *   version, retried on conflict, so a concurrent change is never lost;
 * - a reservation is added and taken out by one atomic call each, so an id
 *   is reserved at most once and released at most once.
 *
 * The invariant, once no handler is running: for each item, its stock
 * plus the quantities of its reservations is what it started with.
 */

import { adjusted, type Item } from "../src/stock.ts";

export type { Item };
export type Reservation = { sku: string; qty: number };

/** The shared state. Each call is atomic; between calls, anything may happen. */
export interface Store {
  getItem(sku: string): Promise<Item | undefined>;
  /** Writes `item` only if the stored version is still `expected`. */
  putItemIf(sku: string, expected: number, item: Item): Promise<boolean>;
  /** Adds the reservation unless `id` is taken; returns whether it did. */
  addReservation(id: string, r: Reservation): Promise<boolean>;
  /** Removes the reservation and returns it, or `undefined` if it is gone. */
  takeReservation(id: string): Promise<Reservation | undefined>;
}

export interface Payments {
  /** Holds the payment for a reservation; rejects if it is declined. */
  hold(id: string, qty: number): Promise<void>;
}

/** Changes an item's stock by `delta`, unless that would make it negative. */
async function adjust(store: Store, sku: string, delta: number): Promise<boolean> {
  for (;;) {
    const item = await store.getItem(sku);
    if (item === undefined || item.stock + delta < 0) return false;
    if (await store.putItemIf(sku, item.version, adjusted(item, delta))) return true;
  }
}

/**
 * Reserves `qty` of `sku` as reservation `id`. Returns false if there is
 * not enough stock or `id` is taken; rethrows a declined payment. Either
 * way it puts the stock back first. (A real service would also void the
 * payment hold of a taken `id`.)
 */
export async function reserve(
  store: Store,
  payments: Payments,
  id: string,
  sku: string,
  qty: number,
): Promise<boolean> {
  if (!(await store.addReservation(id, { sku, qty }))) return false; // BUG: before the stock is taken
  if (!(await adjust(store, sku, -qty))) {
    await store.takeReservation(id);
    return false;
  }
  try {
    await payments.hold(id, qty);
  } catch (e) {
    await store.takeReservation(id);
    await adjust(store, sku, qty);
    throw e;
  }
  return true;
}

/** Cancels reservation `id` and returns its stock. False if it is gone. */
export async function cancel(store: Store, id: string): Promise<boolean> {
  const r = await store.takeReservation(id);
  if (r === undefined) return false;
  await adjust(store, r.sku, r.qty);
  return true;
}

/** A store in memory. Each method is one atomic step, like one database call. */
export class MemoryStore implements Store {
  items = new Map<string, Item>();
  reservations = new Map<string, Reservation>();

  async getItem(sku: string) {
    const item = this.items.get(sku);
    return item && { ...item };
  }
  async putItemIf(sku: string, expected: number, item: Item) {
    if (this.items.get(sku)?.version !== expected) return false;
    this.items.set(sku, { ...item });
    return true;
  }
  async addReservation(id: string, r: Reservation) {
    if (this.reservations.has(id)) return false;
    this.reservations.set(id, { ...r });
    return true;
  }
  async takeReservation(id: string) {
    const r = this.reservations.get(id);
    this.reservations.delete(id);
    return r;
  }
}
