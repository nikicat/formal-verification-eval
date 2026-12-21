/**
 * `isqrt`, Barrett and Montgomery reduction of `src/lib.rs`,
 * `src/barrett.rs` and `src/montgomery.rs`, in TypeScript.
 *
 * `u32` and `u64` arithmetic is written in `bigint`: it is exact, as the
 * Rust is, and LemmaScript reads it as mathematical integers, so what it
 * proves is what runs. Rust's wrapping `u32` arithmetic becomes `% R` on
 * non-negative values (`wrap`). `Math.imul` and `>>>`, the usual way to
 * write it in `number`, LemmaScript does not translate.
 *
 * `barrettReduceNumber` and `montgomeryReduceNumber` are the same
 * reductions in `number`, written as TypeScript usually is. LemmaScript
 * proves both, because to it a `number` is an integer, but their products
 * exceed 2^53 and are rounded at run time. Barrett's slack absorbs the
 * rounding, so it is right anyway (by an argument Dafny never sees);
 * Montgomery needs `t + m·q` to be an exact multiple of 2^32, and is wrong
 * for about half of all inputs (`arith.test.ts`).
 *
 * The `//@` comments are LemmaScript contracts; `arith.dfy` holds the
 * hand-written part of the Dafny proof.
 */

/** Integer square root: the largest `r` with `r * r <= n`. */
export function isqrt(n: number): number {
  //@ type n nat
  //@ ensures \result * \result <= n && n < (\result + 1) * (\result + 1)
  let lo = 0;
  let hi = n;
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= n
    //@ invariant lo * lo <= n && n < (hi + 1) * (hi + 1)
    //@ decreases hi - lo
    const mid = lo + Math.floor((hi - lo + 1) / 2);
    if (mid <= Math.floor(n / mid)) {
      lo = mid;
    } else {
      hi = mid - 1;
    }
  }
  return lo;
}

/** 2^32, the radix of Barrett's estimate and Montgomery's R. */
export function r32(): bigint {
  return 4294967296n;
}

/** Barrett's constant for `q`: ⌊2^32 / q⌋. */
export function barrettM(q: bigint): bigint {
  //@ requires 1n < q && q < r32()
  //@ ensures \result * q <= r32() && r32() < (\result + 1n) * q
  return r32() / q;
}

/** `x mod q`, by Barrett's estimate of `x / q`. */
export function barrettReduce(q: bigint, m: bigint, x: bigint): bigint {
  //@ requires 1n < q && q < r32()
  //@ requires m * q <= r32() && r32() < (m + 1n) * q
  //@ requires 0n <= x && x < r32()
  //@ ensures 0n <= \result && \result < q && (x - \result) % q === 0n
  const quot = (x * m) >> 32n;
  const r = x - quot * q;
  return r >= q ? r - q : r;
}

/** The same reduction in `number`: proved, and `x * m` is rounded above 2^53. */
export function barrettReduceNumber(q: number, m: number, x: number): number {
  //@ requires 1 < q && q < 4294967296
  //@ requires m * q <= 4294967296 && 4294967296 < (m + 1) * q
  //@ requires 0 <= x && x < 4294967296
  //@ ensures 0 <= \result && \result < q && (x - \result) % q === 0
  const quot = Math.floor((x * m) / 4294967296);
  const r = x - quot * q;
  return r >= q ? r - q : r;
}

/** `a mod 2^32`, for `a >= 0`: a wrapping `u32` result. */
export function wrap(a: bigint): bigint {
  //@ requires 0n <= a
  //@ ensures 0n <= \result && \result < r32() && (a - \result) % r32() === 0n
  return a % r32();
}

/** One step of Newton's iteration for the inverse of `q` modulo 2^32. */
export function newtonStep(q: bigint, x: bigint): bigint {
  //@ inline-ensures
  //@ requires 0n < q && q < r32() && 0n <= x && x < r32()
  //@ ensures 0n <= \result && \result < r32()
  return wrap(x * (r32() + 2n - wrap(q * x)));
}

/** `-q⁻¹ mod 2^32`, for odd `q`: Montgomery's constant. */
export function montgomeryQinv(q: bigint): bigint {
  //@ requires 1n < q && q < 2147483648n && q % 2n === 1n
  //@ ensures 0n <= \result && \result < r32() && (q * \result) % r32() === r32() - 1n
  const x0 = q; // q·q ≡ 1 (mod 8) for odd q
  const x1 = newtonStep(q, x0); // mod 2^6
  const x2 = newtonStep(q, x1); // mod 2^12
  const x3 = newtonStep(q, x2); // mod 2^24
  const x4 = newtonStep(q, x3); // mod 2^48, so mod 2^32
  return wrap(r32() - x4);
}

/** `t · 2^-32 mod q`, for `t < q · 2^32`, given `qinv` from `montgomeryQinv`. */
export function montgomeryReduce(q: bigint, qinv: bigint, t: bigint): bigint {
  //@ requires 1n < q && q < 2147483648n
  //@ requires 0n <= qinv && qinv < r32() && (q * qinv) % r32() === r32() - 1n
  //@ requires 0n <= t && t < q * r32()
  //@ ensures 0n <= \result && \result < q && (\result * r32() - t) % q === 0n
  const m = wrap(wrap(t) * qinv);
  const s = t + m * q;
  const u = s >> 32n;
  return u >= q ? u - q : u;
}

/** The same reduction in `number`: proved, but wrong for half of all inputs. */
export function montgomeryReduceNumber(q: number, qinv: number, t: number): number {
  //@ requires 1 < q && q < 2147483648
  //@ requires 0 <= qinv && qinv < 4294967296 && (q * qinv) % 4294967296 === 4294967295
  //@ requires 0 <= t && t < q * 4294967296
  //@ ensures 0 <= \result && \result < q && (\result * 4294967296 - t) % q === 0
  const m = ((t % 4294967296) * qinv) % 4294967296;
  const u = Math.floor((t + m * q) / 4294967296);
  return u >= q ? u - q : u;
}
