// Property-based checks written from SPEC.md alone. See NOTES.md.
import fc from "fast-check";
import { bounded, type ArithImpl, type BstImpl, type IntervalSetImpl, type PumpImpl } from "./blind.harness.ts";

const MAX = 2 ** 32 - 1;
const TWO32 = 1n << 32n;

function fail(msg: string): never {
  throw new Error(msg);
}

/** A u32 biased towards 0, the top of the range, powers of two ± 2, and uniform values. */
const edgyU32: fc.Arbitrary<number> = fc.oneof(
  { arbitrary: fc.integer({ min: 0, max: 63 }), weight: 2 },
  { arbitrary: fc.integer({ min: MAX - 63, max: MAX }), weight: 2 },
  {
    arbitrary: fc
      .tuple(fc.integer({ min: 0, max: 31 }), fc.integer({ min: -2, max: 2 }))
      .map(([k, d]) => Math.min(MAX, Math.max(0, 2 ** k + d))),
    weight: 2,
  },
  { arbitrary: fc.integer({ min: 0, max: MAX }), weight: 4 },
);

// ---- isqrt ----

const squareNear = (lo: number, hi: number, dd: number) =>
  fc
    .tuple(fc.integer({ min: lo, max: hi }), fc.integer({ min: -dd, max: dd }))
    .map(([k, d]) => Math.min(MAX, Math.max(0, k * k + d)));

export const blindIsqrt = (impl: ArithImpl): fc.IProperty<unknown> =>
  fc.property(
    fc.array(
      fc.oneof(
        { arbitrary: edgyU32, weight: 3 },
        { arbitrary: squareNear(0, 65535, 1), weight: 3 },
        { arbitrary: squareNear(65000, 65535, 2), weight: 2 },
      ),
      { minLength: 1, maxLength: 20 },
    ),
    (ns) => {
      for (const n of ns) {
        const r = bounded(impl.isqrt, n);
        if (!Number.isInteger(r) || r < 0) fail(`isqrt(${n}) = ${r}: not a non-negative integer`);
        const R = BigInt(r), N = BigInt(n);
        if (R * R > N) fail(`isqrt(${n}) = ${r}: r*r > n`);
        if ((R + 1n) * (R + 1n) <= N) fail(`isqrt(${n}) = ${r}: (r+1)^2 <= n, not the largest`);
      }
    },
  );

// ---- Barrett ----

const big = (min: bigint, max: bigint) => fc.bigInt({ min, max });

const barrettQ: fc.Arbitrary<bigint> = fc.oneof(
  { arbitrary: big(2n, 100n), weight: 3 },
  {
    arbitrary: fc
      .tuple(fc.integer({ min: 1, max: 31 }), fc.integer({ min: -1, max: 1 }))
      .map(([k, d]) => (1n << BigInt(k)) + BigInt(d))
      .filter((q) => q > 1n),
    weight: 3,
  },
  { arbitrary: big(TWO32 - 100n, TWO32 - 1n), weight: 2 },
  { arbitrary: big(1n << 31n, TWO32 - 1n), weight: 1 },
  { arbitrary: big(2n, TWO32 - 1n), weight: 3 },
);

const barrettX = (q: bigint): fc.Arbitrary<bigint> => {
  const kmax = (TWO32 - 1n) / q;
  const clamp = (v: bigint) => (v < 0n ? 0n : v > TWO32 - 1n ? TWO32 - 1n : v);
  return fc.oneof(
    { arbitrary: edgyU32.map(BigInt), weight: 3 },
    {
      arbitrary: fc.tuple(big(0n, kmax), big(-2n, 2n)).map(([k, d]) => clamp(k * q + d)),
      weight: 3,
    },
    {
      // The top multiples of q, plus any remainder: the largest quotients.
      arbitrary: fc
        .tuple(big(kmax > 3n ? kmax - 3n : 0n, kmax), big(0n, q - 1n))
        .map(([k, r]) => clamp(k * q + r)),
      weight: 2,
    },
  );
};

export const blindBarrett = (impl: ArithImpl): fc.IProperty<unknown> =>
  fc.property(
    barrettQ.chain((q) => fc.tuple(fc.constant(q), fc.array(barrettX(q), { minLength: 1, maxLength: 30 }))),
    ([q, xs]) => {
      const m = bounded(impl.barrettM, q);
      if (m !== TWO32 / q) fail(`barrettM(${q}) = ${m}, expected ${TWO32 / q}`);
      for (const x of xs) {
        const r = bounded(impl.barrettReduce, q, m, x);
        if (r !== x % q) fail(`barrettReduce(${q}, ${m}, ${x}) = ${r}, expected ${x % q}`);
      }
    },
  );

// ---- Montgomery ----

const QMAX_M = (1n << 31n) - 1n;

const montgomeryQ: fc.Arbitrary<bigint> = fc.oneof(
  { arbitrary: big(1n, 50n).map((k) => 2n * k + 1n), weight: 3 },
  { arbitrary: fc.integer({ min: 1, max: 30 }).map((k) => (1n << BigInt(k)) + 1n), weight: 2 },
  { arbitrary: fc.integer({ min: 2, max: 31 }).map((k) => (1n << BigInt(k)) - 1n), weight: 2 },
  { arbitrary: big(0n, 100n).map((k) => QMAX_M - 2n * k), weight: 2 },
  { arbitrary: big(1n, (1n << 30n) - 1n).map((k) => 2n * k + 1n), weight: 3 },
);

const montgomeryT = (q: bigint): fc.Arbitrary<bigint> => {
  const top = q << 32n; // t < top
  const clamp = (v: bigint) => (v < 0n ? 0n : v > top - 1n ? top - 1n : v);
  return fc.oneof(
    { arbitrary: big(0n, 1000n), weight: 2 },
    { arbitrary: big(top - 1000n > 0n ? top - 1000n : 0n, top - 1n), weight: 2 },
    { arbitrary: big(0n, top - 1n), weight: 2 },
    { arbitrary: fc.tuple(big(0n, TWO32 - 1n), big(0n, 2n)).map(([k, d]) => clamp(k * q + d)), weight: 2 },
    { arbitrary: fc.tuple(big(0n, q - 1n), big(-2n, 2n)).map(([k, d]) => clamp((k << 32n) + d)), weight: 1 },
    { arbitrary: edgyU32.map(BigInt), weight: 1 },
  );
};

const mod = (a: bigint, q: bigint) => ((a % q) + q) % q;

export const blindMontgomery = (impl: ArithImpl): fc.IProperty<unknown> =>
  fc.property(
    montgomeryQ.chain((q) => fc.tuple(fc.constant(q), fc.array(montgomeryT(q), { minLength: 1, maxLength: 30 }))),
    ([q, ts]) => {
      const qinv = bounded(impl.montgomeryQinv, q);
      if (typeof qinv !== "bigint" || qinv < 0n || qinv >= TWO32) fail(`montgomeryQinv(${q}) = ${qinv}: not in [0, 2^32)`);
      if (mod(q * qinv + 1n, TWO32) !== 0n) fail(`montgomeryQinv(${q}) = ${qinv}: q*qinv is not -1 mod 2^32`);
      for (const t of ts) {
        const r = bounded(impl.montgomeryReduce, q, qinv, t);
        if (typeof r !== "bigint" || r < 0n || r >= q) fail(`montgomeryReduce(${q}, ${qinv}, ${t}) = ${r}: not in [0, q)`);
        if (mod((r << 32n) - t, q) !== 0n) fail(`montgomeryReduce(${q}, ${qinv}, ${t}) = ${r}: r*2^32 is not t mod q`);
      }
    },
  );

// ---- Interval set ----

type ISRange = { lo: number; hi: number };
type ISOp = { insert: boolean; a: number; b: number };

const point: fc.Arbitrary<number> = fc.oneof(
  { arbitrary: fc.integer({ min: 0, max: 39 }), weight: 5 },
  { arbitrary: fc.integer({ min: MAX - 40, max: MAX }), weight: 2 },
  { arbitrary: fc.integer({ min: 1000, max: 1039 }), weight: 1 },
  { arbitrary: edgyU32, weight: 1 },
);

const pair: fc.Arbitrary<[number, number]> = fc.oneof(
  { arbitrary: fc.tuple(point, point).map(([a, b]): [number, number] => (a <= b ? [a, b] : [b, a])), weight: 6 },
  {
    arbitrary: fc
      .tuple(point, fc.integer({ min: 0, max: 3 }))
      .map(([a, l]): [number, number] => [a, Math.min(MAX, a + l)]),
    weight: 3,
  },
  { arbitrary: fc.tuple(point, point), weight: 1 },
);

const isOp: fc.Arbitrary<ISOp> = fc
  .tuple(fc.boolean(), fc.boolean(), pair)
  .map(([i1, i2, [a, b]]) => ({ insert: i1 || i2, a, b })); // 3/4 inserts

/** Membership by the last operation covering x. */
const memberOf = (ops: ISOp[], x: number): boolean => {
  for (let i = ops.length - 1; i >= 0; i--) {
    const o = ops[i]!;
    if (o.a <= x && x < o.b) return o.insert;
  }
  return false;
};

/** The canonical ranges of the model: membership changes only at endpoints. */
const modelRanges = (ops: ISOp[]): ISRange[] => {
  const pts = [...new Set(ops.flatMap((o) => [o.a, o.b]))].sort((x, y) => x - y);
  const out: ISRange[] = [];
  for (let i = 0; i + 1 < pts.length; i++) {
    const p = pts[i]!, q = pts[i + 1]!;
    if (!memberOf(ops, p)) continue;
    const last = out[out.length - 1];
    if (last && last.hi === p) last.hi = q;
    else out.push({ lo: p, hi: q });
  }
  return out;
};

const show = (s: readonly ISRange[]) => JSON.stringify(s.map((r) => [r.lo, r.hi]));
const showOp = (o: ISOp) => `${o.insert ? "insert" : "remove"}(${o.a}, ${o.b})`;

export const blindIntervalSet = (impl: IntervalSetImpl): fc.IProperty<unknown> =>
  fc.property(
    fc.array(isOp, { maxLength: 25 }),
    fc.array(point, { maxLength: 5 }),
    (ops, extra) => {
      let s: ISRange[] = [];
      for (let n = 0; n < ops.length; n++) {
        const o = ops[n]!;
        const before = show(s);
        const prev = s;
        const next = o.insert ? impl.insertRange(prev, o.a, o.b) : impl.removeRange(prev, o.a, o.b);
        const done = ops.slice(0, n + 1);
        const hist = done.map(showOp).join("; ");
        if (show(prev) !== before) fail(`${showOp(o)} modified its input: ${before} became ${show(prev)}`);
        if (!Array.isArray(next)) fail(`${showOp(o)} did not return an array`);
        for (let k = 0; k < next.length; k++) {
          const r = next[k]!;
          if (!Number.isInteger(r.lo) || !Number.isInteger(r.hi)) fail(`after ${hist}: non-integer range ${JSON.stringify(r)}`);
          if (!(r.lo < r.hi)) fail(`after ${hist}: empty range ${JSON.stringify(r)} at ${k} in ${show(next)}`);
          if (k + 1 < next.length && !(r.hi < next[k + 1]!.lo))
            fail(`after ${hist}: ranges ${k} and ${k + 1} overlap or touch: ${show(next)}`);
        }
        const want = modelRanges(done);
        if (show(next) !== show(want)) fail(`after ${hist}: ranges ${show(next)}, expected ${show(want)}`);
        const probe = [0, 1, MAX - 1, MAX, ...extra];
        for (const d of done) for (const p of [d.a, d.b]) probe.push(p, Math.max(0, p - 1), Math.min(MAX, p + 1));
        for (const x of probe) {
          const c = impl.contains(next, x);
          if (c !== memberOf(done, x)) fail(`after ${hist}: contains(${x}) = ${c}`);
        }
        s = next;
      }
    },
  );

// ---- Binary search tree ----

type Tree = ReturnType<BstImpl["empty"]>;

/** Keys in order, and whether the search-tree order holds everywhere (own definition). */
function inorder(t: Tree, out: number[], lo: number, hi: number): boolean {
  if (t.kind === "leaf") return true;
  if (t.kind !== "node") return false;
  if (!(lo < t.key && t.key < hi)) return false;
  const okL = inorder(t.left, out, lo, t.key);
  out.push(t.key);
  return inorder(t.right, out, t.key, hi) && okL;
}

const bstKey: fc.Arbitrary<number> = fc.oneof(
  { arbitrary: fc.integer({ min: 0, max: 29 }), weight: 4 },
  { arbitrary: edgyU32, weight: 3 },
);

const bstKeys: fc.Arbitrary<number[]> = fc.oneof(
  { arbitrary: fc.array(bstKey, { maxLength: 40 }), weight: 4 },
  { arbitrary: fc.array(bstKey, { maxLength: 40 }).map((v) => v.sort((a, b) => a - b)), weight: 1 },
  { arbitrary: fc.array(bstKey, { maxLength: 40 }).map((v) => v.sort((a, b) => b - a)), weight: 1 },
);

export const blindBst = (impl: BstImpl): fc.IProperty<unknown> =>
  fc.property(bstKeys, fc.array(bstKey, { maxLength: 10 }), (keys, extra) => {
    const probe = [0, 1, MAX - 1, MAX, ...extra];
    for (const k of keys) probe.push(k, Math.max(0, k - 1), Math.min(MAX, k + 1));
    let t = impl.empty();
    const model = new Set<number>();
    for (const x of probe) if (impl.contains(t, x)) fail(`empty() contains ${x}`);
    for (let n = 0; n < keys.length; n++) {
      const k = keys[n]!;
      t = impl.insert(t, k);
      model.add(k);
      const hist = JSON.stringify(keys.slice(0, n + 1));
      const got: number[] = [];
      if (!inorder(t, got, -Infinity, Infinity)) fail(`after inserting ${hist}: not a search tree`);
      const want = [...model].sort((a, b) => a - b);
      if (JSON.stringify(got) !== JSON.stringify(want))
        fail(`after inserting ${hist}: keys ${JSON.stringify(got)}, expected ${JSON.stringify(want)}`);
      for (const x of probe) {
        const c = impl.contains(t, x);
        if (c !== model.has(x)) fail(`after inserting ${hist}: contains(${x}) = ${c}`);
      }
    }
  });

// ---- Infusion pump keypad ----

type PState = ReturnType<PumpImpl["initial"]>;
type PAction = Parameters<PumpImpl["step"]>[1];
type PMode = PState["mode"];

const UNIT: Record<PMode, string> = { rate: "mL/h", volume: "mL" };
const DIGITS = 3;
const other = (m: PMode): PMode => (m === "rate" ? "volume" : "rate");

/** The reducer as SPEC.md describes it. */
function model(s: PState, a: PAction): PState {
  const stored = (m: PMode, st: PState) => (m === "rate" ? st.rate : st.volume);
  switch (a.kind) {
    case "digit": {
      if (s.entry.length >= DIGITS) return s;
      const entry = s.entry === "0" ? String(a.d) : s.entry + String(a.d);
      return { ...s, entry, shown: entry };
    }
    case "enter": {
      if (s.entry === "") return s;
      const v = Number(s.entry);
      const t = s.mode === "rate" ? { ...s, rate: v } : { ...s, volume: v };
      return { ...t, entry: "", shown: String(v) };
    }
    case "mode": {
      const mode = other(s.mode);
      const t = { ...s, mode, unit: UNIT[mode] };
      return s.entry !== "" ? { ...t, shown: s.entry } : { ...t, shown: String(stored(mode, s)) };
    }
    case "clear":
      return { ...s, entry: "", shown: String(stored(s.mode, s)) };
  }
}

const action: fc.Arbitrary<PAction> = fc.oneof(
  { arbitrary: fc.integer({ min: 0, max: 9 }).map((d): PAction => ({ kind: "digit", d })), weight: 5 },
  { arbitrary: fc.constant<PAction>({ kind: "digit", d: 0 }), weight: 1 },
  { arbitrary: fc.constant<PAction>({ kind: "mode" }), weight: 3 },
  { arbitrary: fc.constant<PAction>({ kind: "enter" }), weight: 3 },
  { arbitrary: fc.constant<PAction>({ kind: "clear" }), weight: 1 },
);

const showState = (s: PState) =>
  JSON.stringify({ mode: s.mode, entry: s.entry, rate: s.rate, volume: s.volume, shown: s.shown, unit: s.unit });
const showAct = (a: PAction) => (a.kind === "digit" ? String(a.d) : a.kind);

export const blindPump = (impl: PumpImpl): fc.IProperty<unknown> =>
  fc.property(fc.array(action, { minLength: 1, maxLength: 60 }), (actions) => {
    if (impl.unitOf("rate") !== "mL/h") fail(`unitOf("rate") = ${impl.unitOf("rate")}`);
    if (impl.unitOf("volume") !== "mL") fail(`unitOf("volume") = ${impl.unitOf("volume")}`);
    if (impl.MAX_DIGITS !== DIGITS) fail(`MAX_DIGITS = ${impl.MAX_DIGITS}`);
    let s = impl.initial();
    const init: PState = { mode: "rate", entry: "", rate: 0, volume: 0, shown: "0", unit: "mL/h" };
    if (showState(s) !== showState(init)) fail(`initial() = ${showState(s)}, expected ${showState(init)}`);
    for (let n = 0; n < actions.length; n++) {
      const a = actions[n]!;
      const want = model(s, a);
      const next = impl.step(s, a);
      const hist = actions.slice(0, n + 1).map(showAct).join(" ");
      // The safety requirement, checked on its own so that its failure is named.
      if (next.unit !== UNIT[next.mode]) fail(`after ${hist}: unit ${next.unit} shown in mode ${next.mode}`);
      if (next.entry === "" && next.shown !== String(next.mode === "rate" ? next.rate : next.volume))
        fail(`after ${hist}: between entries the display shows ${next.shown}, not the ${next.mode} ${showState(next)}`);
      if (showState(next) !== showState(want)) fail(`after ${hist}: state ${showState(next)}, expected ${showState(want)}`);
      s = next;
    }
  });
