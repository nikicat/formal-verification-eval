/**
 * A tla-ts model of `orders.ts`: two transactions, each a `reserve`, under
 * one isolation level, with one step per SQL statement.
 *
 * The database is modelled, not run. Its semantics, per level:
 * - **read committed**: each statement reads the latest committed data.
 *   An `UPDATE` waits for the row's lock; a conditional `UPDATE` then
 *   re-reads the latest committed row (Postgres's EvalPlanQual).
 * - **repeatable read**: snapshot isolation. Reads come from a snapshot
 *   taken at the transaction's first statement, not at `begin` (as
 *   Postgres does: `orders.conformance.ts` found the difference); an
 *   `UPDATE` of a row that another transaction changed since the snapshot
 *   aborts (first updater wins).
 * - **serializable**: repeatable read, plus a check at commit that nothing
 *   the transaction read has changed since its snapshot. That is
 *   serializable but stricter than Postgres's SSI, which aborts only on
 *   a dangerous cycle; both forbid every anomaly checked here.
 * An aborted transaction starts again, as `reserve` retries it.
 *
 * `make ts` checks it once per configuration, rewriting the two
 * constants below.
 *
 *   npx tla src/orders.tla.ts
 */

type Isolation = "read committed" | "repeatable read" | "serializable";
type Style = "naive" | "locking";
const ISOLATION = "read committed" as Isolation;
const STYLE = "naive" as Style;

type Txn = 0 | 1;
type Cust = 0 | 1;
type Sku = 0 | 1;
type Qty = 1 | 2;
const QUOTA = 2;
const START = [2, 2];

// The committed database: stock per item, reservations as a quantity per
// (customer, item), and a version per row (an item; a customer's set of
// reservations) that counts its commits.
let stock = [START[0], START[1]];
let held = [0, 0, 0, 0]; // index cust * 2 + sku
let itemVer = [0, 0];
let custVer = [0, 0];
// Row locks: the transaction holding each, or -1.
let itemLock = [-1, -1];
let custLock = [-1, -1];

type Pc =
  | "idle" | "begin"
  | "readStock" | "readSum" | "update" | "insert" | "commit" // naive
  | "lockCust" | "lockedSum" | "condUpdate" // locking
  | "done";
let pc: Pc[] = ["idle", "idle"];
let cust: number[] = [0, 0];
let sku: number[] = [0, 0];
let qty: number[] = [0, 0];
// The snapshot taken at the first statement, of the rows this transaction touches.
let snapStock = [0, 0];
let snapSum = [0, 0];
let snapItemVer = [0, 0];
let snapCustVer = [0, 0];
// What it read, and what it will write at commit (-1: nothing).
let seen = [0, 0];
let readItem = [false, false];
let readCust = [false, false];
let newStock = [-1, -1];
let inserting = [false, false];

const set = <T>(a: T[], t: number, v: T): T[] => a.map((x, i) => (i === t ? v : x));
const sumOf = (c: number) => held[c * 2] + held[c * 2 + 1];
const snapshotted = ISOLATION !== "read committed";

export const start = (t: Txn, c: Cust, s: Sku, q: Qty) => {
  if (pc[t] !== "idle") return;
  cust = set(cust, t, c);
  sku = set(sku, t, s);
  qty = set(qty, t, q);
  pc = set(pc, t, "begin");
};

/** Releases `t`'s locks and drops its writes; it then retries or is done. */
const end = (t: Txn, next: Pc) => {
  itemLock = itemLock.map((x) => (x === t ? -1 : x));
  custLock = custLock.map((x) => (x === t ? -1 : x));
  newStock = set(newStock, t, -1);
  inserting = set(inserting, t, false);
  readItem = set(readItem, t, false);
  readCust = set(readCust, t, false);
  pc = set(pc, t, next);
};
const abort = (t: Txn) => end(t, "begin"); // serialization failure: retry
const refuse = (t: Txn) => end(t, "done"); // rollback: no stock, or over quota

/** Takes `t`'s snapshot: Postgres does at a transaction's first statement. */
const snapshotNow = (t: Txn) => {
  snapStock = set(snapStock, t, stock[sku[t]]);
  snapSum = set(snapSum, t, sumOf(cust[t]));
  snapItemVer = set(snapItemVer, t, itemVer[sku[t]]);
  snapCustVer = set(snapCustVer, t, custVer[cust[t]]);
};

export const step = (t: Txn) => {
  const at = pc[t];
  const s = sku[t];
  const c = cust[t];
  if (at === "begin") {
    pc = set(pc, t, STYLE === "naive" ? "readStock" : "lockCust");
  } else if (at === "readStock") {
    snapshotNow(t); // the first statement of the naive style
    // select stock from items where sku = $1
    const v = snapshotted ? snapStock[t] : stock[s];
    seen = set(seen, t, v);
    readItem = set(readItem, t, true);
    if (v < qty[t]) refuse(t);
    else pc = set(pc, t, "readSum");
  } else if (at === "readSum" || at === "lockedSum") {
    // select sum(qty) from reservations where customer = $1
    const n = snapshotted ? snapSum[t] : sumOf(c);
    readCust = set(readCust, t, true);
    if (n + qty[t] > QUOTA) refuse(t);
    else pc = set(pc, t, at === "readSum" ? "update" : "condUpdate");
  } else if (at === "lockCust") {
    // select id from customers where id = $1 for update
    if (custLock[c] !== -1 && custLock[c] !== t) return; // waits
    snapshotNow(t); // the first statement of the locking style
    if (snapshotted && custVer[c] !== snapCustVer[t]) return abort(t);
    custLock = set(custLock, c, t);
    pc = set(pc, t, "lockedSum");
  } else if (at === "update" || at === "condUpdate") {
    // naive: update items set stock = $2 (what it computed)
    // locking: update items set stock = stock - $2 where stock >= $2
    if (itemLock[s] !== -1 && itemLock[s] !== t) return; // waits
    if (snapshotted && itemVer[s] !== snapItemVer[t]) return abort(t);
    itemLock = set(itemLock, s, t);
    if (at === "update") {
      newStock = set(newStock, t, seen[t] - qty[t]);
    } else {
      const latest = snapshotted ? snapStock[t] : stock[s];
      if (latest < qty[t]) return refuse(t);
      newStock = set(newStock, t, latest - qty[t]);
    }
    pc = set(pc, t, "insert");
  } else if (at === "insert") {
    inserting = set(inserting, t, true);
    pc = set(pc, t, "commit");
  } else if (at === "commit") {
    if (ISOLATION === "serializable") {
      if (readItem[t] && itemVer[s] !== snapItemVer[t]) return abort(t);
      if (readCust[t] && custVer[c] !== snapCustVer[t]) return abort(t);
    }
    if (newStock[t] !== -1) {
      stock = set(stock, s, newStock[t]);
      itemVer = set(itemVer, s, itemVer[s] + 1);
    }
    if (inserting[t]) {
      held = set(held, c * 2 + s, held[c * 2 + s] + qty[t]);
      custVer = set(custVer, c, custVer[c] + 1);
    }
    end(t, "done");
  }
};

const quiet = () => pc.every((x) => x === "idle" || x === "done");

/** The state, for `orders.conformance.ts`, which runs the model next to Postgres. */
export const snapshot = () => ({ stock: [...stock], held: [...held], pc: [...pc] });

/** Once both are done, each item's stock and reservations add up to what it had. */
export const stockConserved = () =>
  !quiet() || [0, 1].every((s) => stock[s] >= 0 && stock[s] + held[s] + held[2 + s] === START[s]);

/** No customer holds more than the quota, in what is committed. */
export const withinQuota = () => sumOf(0) <= QUOTA && sumOf(1) <= QUOTA;
