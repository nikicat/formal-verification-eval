/**
 * Races between service instances on a real Postgres, under fast-check's
 * scheduler.
 *
 * Each `reserve` of a batch runs on its own connection, as another
 * instance of the service would. The scheduler decides when each of its
 * statements is sent and when each result reaches the application;
 * Postgres decides the rest: a statement can wait for a lock, or be
 * aborted. Once the batch has settled, the stock and quota invariants are
 * read back from the database.
 *
 * Needs a database: `FV_PG`, by default the container `make ts-db` starts.
 */
import fc from "fast-check";
import pg from "pg";
import { QUOTA, reserve, schema, type Isolation, type Sql, type Style } from "./orders.ts";

export const url = process.env.FV_PG ?? "postgres://postgres:fv@127.0.0.1:55432/postgres";

export type Invariant = "stock" | "quota";

const sku = fc.constantFrom("a", "b");
const customer = fc.constantFrom("c1", "c2");
const call = fc.record({ customer, sku, qty: fc.integer({ min: 1, max: 2 }) });

export const scenario = fc.record({
  stock: fc.record({ a: fc.integer({ min: 1, max: 3 }), b: fc.integer({ min: 1, max: 3 }) }),
  batch: fc.array(call, { minLength: 2, maxLength: 3 }),
});

/** Connections: one to set up and read back, one per concurrent reserve. */
export async function connect(n = 3) {
  const open = async () => {
    const c = new pg.Client({ connectionString: url });
    await c.connect();
    // Find deadlocks fast; the default waits a second.
    await c.query("set deadlock_timeout = '20ms'");
    return c;
  };
  const admin = await open();
  await admin.query("drop table if exists reservations, customers, items");
  await admin.query(schema);
  const workers = await Promise.all(Array.from({ length: n }, open));
  return { admin, workers, close: () => Promise.all([admin, ...workers].map((c) => c.end())) };
}

type Conns = Awaited<ReturnType<typeof connect>>;

/** A connection whose statements go out, and come back, when the scheduler says. */
function scheduled(s: fc.Scheduler, who: string, c: Sql): Sql {
  return {
    async query(text, params) {
      const what = `${who}: ${text.replace(/\s+/g, " ")}${params ? " " + JSON.stringify(params) : ""}`;
      await s.schedule(Promise.resolve(), what);
      const result = await c.query(text, params).catch((e: Error & { code?: string }) => {
        throw Object.assign(e, { message: `${e.message} (${e.code})` });
      });
      await s.schedule(Promise.resolve(), `${what} returns ${JSON.stringify(result.rows)}`);
      return result;
    },
  };
}

/** Runs `pending` to the end, letting the scheduler go whenever it has something to release. */
async function drive(s: fc.Scheduler, pending: Promise<unknown>[]) {
  let settled = false;
  void Promise.allSettled(pending).then(() => (settled = true));
  while (!settled) {
    if (s.count() > 0) await s.waitNext(1);
    else await new Promise((r) => setTimeout(r, 1)); // a statement is waiting in Postgres
  }
}

/** Null if `inv` holds in the database, else how it is broken. */
async function broken(db: Sql, inv: Invariant, stock: Record<string, number>): Promise<string | null> {
  if (inv === "stock") {
    for (const [k, start] of Object.entries(stock)) {
      const left = Number((await db.query("select stock from items where sku = $1", [k])).rows[0].stock);
      const held = Number((await db.query("select coalesce(sum(qty), 0) as n from reservations where sku = $1", [k])).rows[0].n);
      if (left < 0 || left + held !== start) return `${k}: started with ${start}, now ${left} in stock + ${held} reserved`;
    }
  } else {
    const over = await db.query("select customer, sum(qty) as n from reservations group by customer having sum(qty) > $1", [QUOTA]);
    if (over.rows.length) return `${over.rows[0].customer} holds ${over.rows[0].n}, over the quota of ${QUOTA}`;
  }
  return null;
}

/** The property: under `isolation`, the `style` of reserve keeps `inv`. */
export const property = (conns: Conns, isolation: Isolation, style: Style, inv: Invariant) =>
  fc.asyncProperty(fc.scheduler(), scenario, async (s, { stock, batch }) => {
    const { admin, workers } = conns;
    await admin.query("truncate reservations, customers, items restart identity cascade");
    await admin.query("insert into items values ('a', $1), ('b', $2)", [stock.a, stock.b]);
    await admin.query("insert into customers values ('c1'), ('c2')");
    const running = batch.map((b, i) =>
      reserve(scheduled(s, `T${i + 1}`, workers[i]), isolation, style, b.customer, b.sku, b.qty),
    );
    await drive(s, running);
    for (const r of await Promise.allSettled(running)) if (r.status === "rejected") throw r.reason;
    const why = await broken(admin, inv, stock);
    if (why !== null) throw new Error(why);
  });
