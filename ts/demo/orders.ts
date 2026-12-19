/**
 * Runs the Postgres property of src/orders.check.ts for each style of
 * reserve under each isolation level, and prints which invariants each
 * one breaks, with the shortest schedule that breaks it.
 *
 *   node demo/orders.ts        (needs the database of `make ts-db`)
 */
import fc from "fast-check";
import { connect, property, type Invariant } from "../src/orders.check.ts";
import type { Isolation, Style } from "../src/orders.ts";

const configs: [Style, Isolation][] = [
  ["naive", "read committed"],
  ["naive", "repeatable read"],
  ["naive", "serializable"],
  ["locking", "read committed"],
];
const RUNS = Number(process.env.RUNS ?? 300);
const verbose = process.argv.includes("-v");

const conns = await connect();
const found: Record<string, boolean> = {};
try {
  for (const [style, isolation] of configs) {
    for (const inv of ["stock", "quota"] as Invariant[]) {
      const t = Date.now();
      const out = await fc.check(property(conns, isolation, style, inv), { numRuns: RUNS });
      found[`${style}/${isolation}/${inv}`] = out.failed;
      const why = out.failed ? String(out.errorInstance instanceof Error ? out.errorInstance.message : out.errorInstance) : "";
      console.log(`${style}, ${isolation}, ${inv}: ${out.failed ? `broken after ${out.numRuns} cases: ${why}` : `holds in ${RUNS} cases`} (${Date.now() - t} ms)`);
      if (out.failed && verbose) console.log(fc.defaultReportMessage(out));
    }
  }
} finally {
  await conns.close();
}
// What the isolation levels promise: lost updates under read committed,
// write skew under snapshot isolation (Postgres's repeatable read), and
// neither under serializable or with the locks.
const expected: Record<string, boolean> = {
  "naive/read committed/stock": true, "naive/read committed/quota": true,
  "naive/repeatable read/stock": false, "naive/repeatable read/quota": true,
  "naive/serializable/stock": false, "naive/serializable/quota": false,
  "locking/read committed/stock": false, "locking/read committed/quota": false,
};
const wrong = Object.keys(expected).filter((k) => expected[k] !== found[k]);
if (wrong.length) console.log(`unexpected: ${wrong.join(", ")}`);
process.exit(wrong.length ? 1 : 0);
