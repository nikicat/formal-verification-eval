/**
 * Ties `orders.tla.ts` to Postgres, statement by statement: the model of
 * the isolation levels must do what the database does.
 *
 * `orders-models.sh` checks that the model allows the anomalies Postgres
 * allows, per isolation level. That does not show it allows them for the
 * same reasons. Here a walk takes random enabled actions of the model and
 * drives two real `reserve` calls (`orders.ts`), each on its own
 * connection, in lockstep:
 * - `start(t, …)` starts transaction `t` for real;
 * - `step(t)` lets the statement `t` waits to send go to Postgres, and the
 *   result of a statement reach `reserve` only when the model takes the
 *   step that consumes it.
 * Each step must have the same outcome in both: the model waits on a lock
 * exactly when the statement blocks in Postgres (it has not returned after
 * `BLOCKED_MS`; where the model goes on, it must return within
 * `SLOW_MS`), and aborts exactly when Postgres raises a serialization
 * failure or a deadlock. After every action the committed rows must match
 * the model's, and so must where each transaction is.
 *
 * Under serializable the two abort in different cases by design: the
 * model's check at commit (`orders.tla.ts`) is not Postgres's SSI. A walk
 * that reaches an abort only one side makes ends there, and is counted;
 * any other difference fails.
 *
 *     make ts-db && node src/orders.conformance.ts
 *
 * Needs a database: `FV_PG`, by default the container `make ts-db` starts.
 */
import fc from "fast-check";
import pg from "pg";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { reserve, schema, type Isolation, type Sql, type Style } from "./orders.ts";

const url = process.env.FV_PG ?? "postgres://postgres:fv@127.0.0.1:55432/postgres";
/** A statement that has not returned after this long is taken to wait for a lock. */
const BLOCKED_MS = 150;
/**
 * Where the model goes on, how long the statement may take. A statement
 * with no lock to wait for can still be slower than `BLOCKED_MS`: on a CI
 * runner, a `commit` was. One that does wait for a lock never returns,
 * since the other transaction moves only when the walk says, or fails as
 * a deadlock, which is compared below.
 */
const SLOW_MS = 10_000;

type Txn = 0 | 1;
const TXNS: Txn[] = [0, 1];
const SKUS = ["a", "b"];
const CUSTS = ["c1", "c2"];
const START = [2, 2];

type Model = {
  start(t: Txn, c: 0 | 1, s: 0 | 1, q: 1 | 2): void;
  step(t: Txn): void;
  snapshot(): { stock: number[]; held: number[]; pc: string[] };
};

/** The statement `reserve` sends in each state of the model that waits to send one. */
const sends: Record<string, string> = {
  begin: "begin",
  readStock: "select stock",
  readSum: "select coalesce",
  lockedSum: "select coalesce",
  lockCust: "select id from customers",
  update: "update items",
  condUpdate: "update items",
  insert: "insert",
  commit: "commit",
};

type Outcome = { ok: true; value: unknown } | { ok: false; error: Error & { code?: string } };

/** One transaction: a `reserve` whose statements go out, and come back, when the driver says. */
class Gated {
  /** The statement `reserve` asked to send, and has not been let send. */
  asked?: { text: string; send: () => void };
  /** The statement sent, until its result is handed to `reserve`. */
  sent?: { text: string; outcome?: Outcome; deliver: () => void };
  started = false;
  done = false;

  readonly conn: pg.Client;

  constructor(conn: pg.Client) {
    this.conn = conn;
  }

  sql(): Sql {
    return {
      query: (text: string, params?: unknown[]) => {
        // A rollback is the code's reaction to a refusal or an abort, not
        // a step of the model: it goes through at once.
        if (text === "rollback") return this.conn.query(text, params);
        return new Promise((resolve, reject) => {
          this.asked = {
            text,
            send: () => {
              this.asked = undefined;
              const sent: Gated["sent"] = { text, deliver: () => {} };
              this.sent = sent;
              this.conn.query(text, params).then(
                (value) => (sent.outcome = { ok: true, value }),
                (error) => (sent.outcome = { ok: false, error }),
              );
              sent.deliver = () => {
                this.sent = undefined;
                const o = sent.outcome!;
                if (o.ok) resolve(o.value as never);
                else reject(o.error);
              };
            },
          };
        });
      },
    };
  }

  /** The statement this transaction is at: the one it has sent, or the one it asked to send. */
  at(): string | undefined {
    return this.sent?.text ?? this.asked?.text;
  }
}

const tick = () => new Promise((r) => setTimeout(r, 2));

/** Waits until `t`'s sent statement returns, or `ms` pass: whether it returned. */
async function returns(g: Gated, ms: number): Promise<boolean> {
  for (const end = Date.now() + ms; Date.now() < end; await tick()) if (g.sent?.outcome) return true;
  return !!g.sent?.outcome;
}

/** Lets `reserve` run until it asks for its next statement, or ends. */
async function settle(g: Gated) {
  for (let i = 0; i < 500 && !g.asked && !g.done && !g.sent; i++) await tick();
}

const kind = (text: string | undefined) =>
  text === undefined ? undefined : Object.values(sends).find((k) => text.startsWith(k)) ?? text;

/** A copy of the model with `isolation` and `style`, which a walk imports afresh. */
function modelFile(isolation: Isolation, style: Style): string {
  const here = dirname(fileURLToPath(import.meta.url));
  const out = join(here, "..", "..", "target", "orders-conformance");
  mkdirSync(out, { recursive: true });
  const f = join(out, `${style}-${isolation.replace(/ /g, "-")}.tla.ts`);
  const src = readFileSync(join(here, "orders.tla.ts"), "utf8")
    .replace(/^const ISOLATION = .*$/m, `const ISOLATION = "${isolation}" as Isolation;`)
    .replace(/^const STYLE = .*$/m, `const STYLE = "${style}" as Style;`);
  writeFileSync(f, src);
  return pathToFileURL(f).href;
}

let fresh = 0;
/** Walks of `serializable` that ended at an abort only one side made: the allowed difference. */
const extraAborts = { model: 0, postgres: 0 };
/**
 * The walk running, if any. A walk that fast-check stops waiting for (its
 * time limit) runs on; the next one must not start until it has ended,
 * since both would drive the same connections.
 */
let running: Promise<unknown> = Promise.resolve();

export async function connect() {
  const open = async () => {
    const c = new pg.Client({ connectionString: url });
    await c.connect();
    // A deadlock is an abort in the model; find it quickly.
    await c.query("set deadlock_timeout = '20ms'");
    return c;
  };
  const admin = await open();
  await admin.query("drop table if exists reservations, customers, items");
  await admin.query(schema);
  const conns = [await open(), await open()];
  return { admin, conns, close: () => Promise.all([admin, ...conns].map((c) => c.end())) };
}

type Conns = Awaited<ReturnType<typeof connect>>;

/** Null if the committed rows are the model's, else how they differ. */
async function rowsDiffer(admin: pg.Client, m: ReturnType<Model["snapshot"]>): Promise<string | null> {
  for (const [s, sku] of SKUS.entries()) {
    const stock = Number((await admin.query("select stock from items where sku = $1", [sku])).rows[0].stock);
    if (stock !== m.stock[s]) return `${sku}'s stock is ${stock} in Postgres, ${m.stock[s]} in the model`;
    for (const [c, cust] of CUSTS.entries()) {
      const q = "select coalesce(sum(qty), 0) as n from reservations where customer = $1 and sku = $2";
      const held = Number((await admin.query(q, [cust, sku])).rows[0].n);
      if (held !== m.held[c * 2 + s]) return `${cust} holds ${held} of ${sku} in Postgres, ${m.held[c * 2 + s]} in the model`;
    }
  }
  return null;
}

/** Null if each transaction is where the model says, else where they differ. */
function positionsDiffer(gs: Gated[], m: ReturnType<Model["snapshot"]>): string | null {
  for (const t of TXNS) {
    const pc = m.pc[t];
    const code = !gs[t].started ? "idle" : gs[t].done ? "done" : kind(gs[t].at()) ?? "running";
    const model = pc === "idle" || pc === "done" ? pc : (sends[pc] ?? `unmapped state ${pc}`);
    if (code !== model) return `T${t} is at ${code} in Postgres, ${model} (${pc}) in the model`;
  }
  return null;
}

/** The property: every walk of the model is matched by Postgres. */
export const conforms = (conns: Conns, isolation: Isolation, style: Style) => {
  const modelUrl = modelFile(isolation, style);
  return fc.asyncProperty(fc.array(fc.nat(), { minLength: 4, maxLength: 30 }), (choices) => {
    const walk = running.then(() => walkOnce(conns, isolation, style, modelUrl, choices));
    running = walk.catch(() => {});
    return walk;
  });
};

async function walkOnce(conns: Conns, isolation: Isolation, style: Style, modelUrl: string, choices: number[]) {
  {
    const { admin, conns: cs } = conns;
    await admin.query("truncate reservations, customers, items restart identity cascade");
    await admin.query("insert into items values ('a', $1), ('b', $2)", START);
    await admin.query("insert into customers values ('c1'), ('c2')");
    const m: Model = await import(`${modelUrl}?walk=${fresh++}`);
    const gs = cs.map((c) => new Gated(c));
    const reserves: Promise<unknown>[] = [];
    const trace: string[] = [];
    const fail = (why: string) => {
      throw new Error(`${isolation}, ${style}: after ${trace.join(", ")}: ${why}`);
    };
    try {
      for (const choice of choices) {
        const { pc } = m.snapshot();
        const enabled = TXNS.filter((t) => pc[t] !== "done");
        if (enabled.length === 0) break;
        const t = enabled[choice % enabled.length];
        const g = gs[t];
        if (pc[t] === "idle") {
          const c = (choice >> 1) % 2, s = (choice >> 2) % 2, q = ((choice >> 3) % 2) + 1;
          trace.push(`start(T${t}, ${CUSTS[c]}, ${SKUS[s]}, ${q})`);
          m.start(t, c as 0 | 1, s as 0 | 1, q as 1 | 2);
          g.started = true;
          const run = reserve(g.sql(), isolation, style, CUSTS[c], SKUS[s], q);
          reserves.push(run.finally(() => (g.done = true)));
          await settle(g);
        } else {
          trace.push(`step(T${t}) at ${pc[t]}`);
          const before = pc[t];
          m.step(t);
          const after = m.snapshot().pc[t];
          if (!g.sent && g.asked) g.asked.send();
          if (!g.sent) fail(`T${t} has no statement to send in Postgres`);
          const waits = after === before; // the model only stays put to wait for a lock
          const back = await returns(g, waits ? BLOCKED_MS : SLOW_MS);
          const aborted = after === "begin" && before !== "begin";
          if (waits) {
            if (back) {
              const o = g.sent!.outcome!;
              fail(`the model waits for a lock, Postgres ${o.ok ? "ran" : `failed (${o.error.code})`} \`${g.sent!.text}\``);
            }
          } else {
            if (!back) fail(`the model goes on, Postgres still waits in \`${g.sent!.text}\``);
            const o = g.sent!.outcome!;
            const pgAborted = !o.ok && (o.error.code === "40001" || o.error.code === "40P01");
            if (aborted !== pgAborted && isolation === "serializable") {
              // Allowed: the model's check at commit and Postgres's SSI
              // abort in different cases. Either side only retries, so the
              // walk cannot go on in step; it ends here, and is counted.
              extraAborts[aborted ? "model" : "postgres"]++;
              return;
            }
            if (aborted !== pgAborted)
              fail(aborted ? `the model aborts, Postgres ran \`${g.sent!.text}\`${o.ok ? "" : ` and failed (${o.error.code}: ${o.error.message})`}`
                : `Postgres aborts \`${g.sent!.text}\` (${o.ok ? "" : o.error.code}), the model goes on to ${after}`);
            if (!o.ok && !pgAborted) fail(`\`${g.sent!.text}\` failed: ${o.error.message}`);
            g.sent!.deliver();
            await settle(g);
          }
        }
        if (process.env.DEBUG) console.error(trace[trace.length - 1], JSON.stringify(m.snapshot().pc), gs.map((g) => g.at() ?? (g.done ? "done" : "-")));
        // A commit or an abort can let the other transaction's statement return.
        await tick();
        const snap = m.snapshot();
        const why = positionsDiffer(gs, snap) ?? (await rowsDiffer(admin, snap));
        if (why !== null) fail(why);
      }
    } finally {
      // End both transactions, whatever state the walk left them in. The
      // two `reserve` calls are abandoned: nothing is handed to them again.
      if (process.env.DEBUG) console.error("walk over; rolling back");
      await Promise.all(cs.map((c) => c.query("rollback").catch(() => {})));
      if (process.env.DEBUG) console.error("rolled back");
    }
  }
}

/** Runs every configuration and reports, for each, agreement or the first difference. */
async function main() {
  const conns = await connect();
  const configs: [Isolation, Style][] = [
    ["read committed", "naive"], ["repeatable read", "naive"], ["serializable", "naive"], ["read committed", "locking"],
  ];
  let failed = false;
  try {
    for (const [isolation, style] of configs) {
      if (process.env.ONLY && process.env.ONLY !== `${isolation}, ${style}`) continue;
      const out = await fc.check(conforms(conns, isolation, style), {
        numRuns: Number(process.env.RUNS ?? 200),
        // Each shrinking step is a walk on Postgres: report the shortest found in a minute.
        interruptAfterTimeLimit: 60_000,
      });
      if (out.failed) {
        failed = true;
        console.log(`${isolation}, ${style}: differ, after ${out.numRuns} walks`);
        console.log(`  ${String((out.errorInstance as Error | null)?.message ?? "").replace(/^.*?: after /, "after ")}`);
        if (process.env.DEBUG) console.error(out);
      } else {
        const ended = extraAborts.model + extraAborts.postgres;
        console.log(`${isolation}, ${style}: agree on ${out.numRuns} walks` + (ended
          ? `, ${ended} of them ending at an abort only one side made (Postgres ${extraAborts.postgres}, the model ${extraAborts.model})`
          : ""));
        extraAborts.model = extraAborts.postgres = 0;
      }
    }
  } finally {
    await conns.close();
  }
  process.exitCode = failed ? 1 : 0;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) await main();
