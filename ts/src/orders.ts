/**
 * Stock reservations in a SQL database, for service instances that run
 * side by side, each with its own connection: the race is now between
 * transactions, and the database's isolation level decides which
 * interleavings it allows.
 *
 * Two invariants:
 * - **stock**: an item's stock plus its reservations is what it started
 *   with, and is never negative;
 * - **quota**: a customer's reservations, over all items, add up to at
 *   most `QUOTA`.
 *
 * `reserve` comes in two styles:
 * - **naive**: read, decide in the application, write back what it
 *   computed. It is correct only under `SERIALIZABLE`.
 * - **locking**: the stock is changed by one conditional `UPDATE`, and the
 *   customer's row is locked (`SELECT … FOR UPDATE`) before the quota is
 *   checked. It is correct under `READ COMMITTED` as well.
 */

export const QUOTA = 2;

export type Isolation = "read committed" | "repeatable read" | "serializable";
export type Style = "naive" | "locking";

/** A connection: `pg`'s `Client` is one. */
export interface Sql {
  query(text: string, params?: unknown[]): Promise<{ rows: Record<string, unknown>[]; rowCount: number | null }>;
}

export const schema = `
  create table items (sku text primary key, stock int not null);
  create table customers (id text primary key);
  create table reservations (
    id serial primary key,
    customer text not null references customers,
    sku text not null references items,
    qty int not null check (qty > 0)
  );`;

/** Why a reserve did not happen. */
export type Refusal = "no stock" | "over quota";

/**
 * Reserves `qty` of `sku` for `customer`, in one transaction at
 * `isolation`. Returns the refusal, or null if it reserved. Retries a
 * transaction the database aborted (serialization failure, deadlock).
 */
export async function reserve(
  db: Sql,
  isolation: Isolation,
  style: Style,
  customer: string,
  sku: string,
  qty: number,
): Promise<Refusal | null> {
  for (;;) {
    try {
      await db.query(`begin isolation level ${isolation}`);
      const refused = style === "naive"
        ? await naive(db, customer, sku, qty)
        : await locking(db, customer, sku, qty);
      await db.query(refused === null ? "commit" : "rollback");
      return refused;
    } catch (e) {
      await db.query("rollback");
      if (!retryable(e)) throw e;
    }
  }
}

async function naive(db: Sql, customer: string, sku: string, qty: number): Promise<Refusal | null> {
  const item = await db.query("select stock from items where sku = $1", [sku]);
  const stock = Number(item.rows[0].stock);
  if (stock < qty) return "no stock";
  const mine = await db.query("select coalesce(sum(qty), 0) as n from reservations where customer = $1", [customer]);
  if (Number(mine.rows[0].n) + qty > QUOTA) return "over quota";
  await db.query("update items set stock = $2 where sku = $1", [sku, stock - qty]);
  await db.query("insert into reservations (customer, sku, qty) values ($1, $2, $3)", [customer, sku, qty]);
  return null;
}

async function locking(db: Sql, customer: string, sku: string, qty: number): Promise<Refusal | null> {
  await db.query("select id from customers where id = $1 for update", [customer]);
  const mine = await db.query("select coalesce(sum(qty), 0) as n from reservations where customer = $1", [customer]);
  if (Number(mine.rows[0].n) + qty > QUOTA) return "over quota";
  const taken = await db.query("update items set stock = stock - $2 where sku = $1 and stock >= $2", [sku, qty]);
  if (taken.rowCount === 0) return "no stock";
  await db.query("insert into reservations (customer, sku, qty) values ($1, $2, $3)", [customer, sku, qty]);
  return null;
}

/** A serialization failure or a deadlock: the transaction can be retried. */
function retryable(e: unknown): boolean {
  const code = (e as { code?: string }).code;
  return code === "40001" || code === "40P01";
}
