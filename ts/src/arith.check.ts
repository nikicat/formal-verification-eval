/**
 * fast-check properties for `arith.ts`, over any module with its exports,
 * so that `arith.test.ts` runs them on the code and `demo/ports.pbt.ts` on
 * the planted bugs of `demo/arith.ts`.
 *
 * Every call goes through `bounded`, which runs it under `node:vm` with a
 * time limit: a hang then fails the property, and fast-check shrinks it
 * like any other failure.
 */
import vm from "node:vm";
import fc from "fast-check";

export type Impl = typeof import("./arith.ts");

const R = 4294967296n;

/** `f(...args)`, or an exception after 50 ms. */
export function bounded<A extends unknown[], T>(f: (...args: A) => T, ...args: A): T {
  return vm.runInNewContext("f(...args)", { f, args }, { timeout: 50 }) as T;
}

/** Odd moduli below 2^31, uniformly: Montgomery's domain. */
export const oddModulus = fc.bigInt({ min: 1n, max: 2n ** 30n - 1n }).map((k) => 2n * k + 1n);

/** The moduli the NTT uses: how an informed generator might choose them. */
export const nttModulus = fc.constantFrom(3329n, 7681n, 12289n, 8380417n, 2013265921n);

export const isqrtCorrect = (impl: Impl) =>
  fc.property(fc.nat({ max: 2 ** 32 - 1 }), (n) => {
    const r = bounded(impl.isqrt, n);
    return r * r <= n && n < (r + 1) * (r + 1);
  });

export const barrettCorrect = (impl: Impl) =>
  fc.property(fc.bigInt({ min: 2n, max: R - 1n }), fc.bigInt({ min: 0n, max: R - 1n }), (q, x) => {
    return bounded(impl.barrettReduce, q, bounded(impl.barrettM, q), x) === x % q;
  });

export const montgomeryCorrect = (impl: Impl, modulus: fc.Arbitrary<bigint>) =>
  fc.property(
    modulus.chain((q) => fc.tuple(fc.constant(q), fc.bigInt({ min: 0n, max: q * R - 1n }))),
    ([q, t]) => {
      const r = bounded(impl.montgomeryReduce, q, bounded(impl.montgomeryQinv, q), t);
      return 0n <= r && r < q && (r * R - t) % q === 0n;
    },
  );
