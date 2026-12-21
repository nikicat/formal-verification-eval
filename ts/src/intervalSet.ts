/**
 * The interval set of `src/interval_set.rs`, in TypeScript: a set of
 * integers stored as half-open ranges `[lo, hi)`, kept
 *
 * 1. non-empty: `lo < hi`;
 * 2. sorted, and neither overlapping nor touching: `s[k].hi < s[k + 1].lo`.
 *
 * Values are immutable: `insertRange` and `removeRange` return a new array.
 *
 * The `//@` comments are LemmaScript contracts (`lsc gen --backend=lean`
 * turns this file into `intervalSet.def.lean`, which
 * `intervalSet.proof.lean` proves). `intervalSet.tla.ts` model-checks the
 * same functions with tla-ts. `valid` and `memFrom` are ordinary functions:
 * the contracts name them, and the tests and the tla-ts model run them.
 */

export type Range = { lo: number; hi: number };

/** An index into the ranges (a natural number to LemmaScript). */
//@ type nat
export type Index = number;

/** The ranges from index `i` on are non-empty and each ends before the next starts. */
export function validFrom(s: Range[], i: number): boolean {
  //@ type i nat
  //@ decreases s.length - i
  if (i >= s.length) return true;
  if (!(s[i].lo < s[i].hi)) return false;
  if (i + 1 < s.length && !(s[i].hi < s[i + 1].lo)) return false;
  return validFrom(s, i + 1);
}

export function valid(s: Range[]): boolean {
  return validFrom(s, 0);
}

/** `x` is in one of the ranges from index `i` on. */
export function memFrom(s: Range[], i: number, x: number): boolean {
  //@ type i nat
  //@ decreases s.length - i
  if (i >= s.length) return false;
  if (s[i].lo <= x && x < s[i].hi) return true;
  return memFrom(s, i + 1, x);
}

export function mem(s: Range[], x: number): boolean {
  return memFrom(s, 0, x);
}

/**
 * `lo <= x < hi`, as a function: a quantifier over `x` needs a term that
 * holds `x` for Z3 to instantiate it on (a trigger), and arithmetic is not
 * one. Only the Dafny proof needs it.
 */
export function within(lo: number, hi: number, x: number): boolean {
  return lo <= x && x < hi;
}

/**
 * `x` is an integer that a `number` holds exactly: what the proofs take
 * every `number` to be. To LemmaScript it always holds; at run time, the
 * guard (`intervalSet.guarded.ts`) checks it.
 */
export function safeInt(x: number): boolean {
  return Math.floor(x) === x && -9007199254740991 <= x && x <= 9007199254740991;
}

/** The index of the first range with `hi >= x`, or `s.length`: a binary search. */
export function firstEndingAtOrAfter(s: Range[], x: number): Index {
  //@ requires valid(s)
  //@ ensures 0 <= \result && \result <= s.length
  //@ ensures forall(k: nat, 0 <= k && k < \result ==> s[k].hi < x)
  //@ ensures forall(k: nat, \result <= k && k < s.length ==> x <= s[k].hi)
  let lo: Index = 0;
  let hi: Index = s.length;
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= s.length
    //@ invariant forall(k: nat, 0 <= k && k < lo ==> s[k].hi < x)
    //@ invariant forall(k: nat, hi <= k && k < s.length ==> x <= s[k].hi)
    //@ decreases hi - lo
    const mid: Index = Math.floor((lo + hi) / 2);
    //@ assert mid < s.length
    if (s[mid].hi < x) {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  return lo;
}

/** Whether `x` is in the set. */
export function contains(s: Range[], x: number): boolean {
  //@ requires valid(s)
  //@ ensures \result === mem(s, x)
  const i: Index = firstEndingAtOrAfter(s, x);
  return i < s.length && s[i].lo <= x && x < s[i].hi;
}

/** Adds every value of `[a, b)`: merges it with every range it overlaps or touches. */
export function insertRange(s: Range[], a: number, b: number): Range[] {
  //@ requires valid(s)
  //@ requires safeInt(a) && safeInt(b)
  //@ ensures valid(\result)
  //@ ensures forall(x, mem(\result, x) <==> (mem(s, x) || (a <= x && x < b)))
  if (a >= b) return s;
  const i: Index = firstEndingAtOrAfter(s, a);
  let lo = a;
  let hi = b;
  let j: Index = i;
  while (j < s.length && s[j].lo <= b) {
    //@ invariant i <= j && j <= s.length
    //@ invariant j === i ==> lo === a && hi === b
    //@ invariant i < j ==> lo === Math.min(a, s[i].lo) && hi === Math.max(b, s[j - 1].hi)
    //@ invariant forall(k: nat, i <= k && k < j ==> lo <= s[k].lo && s[k].hi <= hi)
    //@ invariant forall(x, within(lo, hi, x) ==> (a <= x && x < b) || exists(k: nat, i <= k && k < j && s[k].lo <= x && x < s[k].hi))
    //@ decreases s.length - j
    if (s[j].lo < lo) lo = s[j].lo;
    if (s[j].hi > hi) hi = s[j].hi;
    j++;
  }
  return [...s.slice(0, i), { lo, hi }, ...s.slice(j)];
}

/** The index of the first range from `i` on that starts at or after `b`, or `s.length`. */
export function firstStartingFrom(s: Range[], i: Index, b: number): Index {
  //@ requires i <= s.length
  //@ ensures i <= \result && \result <= s.length
  //@ ensures forall(k: nat, i <= k && k < \result ==> s[k].lo < b)
  //@ ensures \result < s.length ==> b <= s[\result].lo
  let j: Index = i;
  while (j < s.length && s[j].lo < b) {
    //@ invariant i <= j && j <= s.length
    //@ invariant forall(k: nat, i <= k && k < j ==> s[k].lo < b)
    //@ decreases s.length - j
    j++;
  }
  return j;
}

/**
 * What is left of `s[i..j]` once `[a, b)` is cut out: the part of the first
 * range below `a`, and the part of the last range from `b` on.
 */
export function trim(s: Range[], i: Index, j: Index, a: number, b: number): Range[] {
  //@ requires i <= j && j <= s.length
  //@ ensures \result === trim(s, i, j, a, b)
  if (i >= j) return [];
  const left: Range[] = s[i].lo < a ? [{ lo: s[i].lo, hi: a }] : [];
  const right: Range[] = b < s[j - 1].hi ? [{ lo: b, hi: s[j - 1].hi }] : [];
  return [...left, ...right];
}

/** Removes every value of `[a, b)`: cuts it out of the ranges it overlaps. */
export function removeRange(s: Range[], a: number, b: number): Range[] {
  //@ requires valid(s)
  //@ requires safeInt(a) && safeInt(b)
  //@ ensures valid(\result)
  //@ ensures forall(x, mem(\result, x) <==> (mem(s, x) && !(a <= x && x < b)))
  if (a >= b) return s;
  const i: Index = firstEndingAtOrAfter(s, a);
  const j: Index = firstStartingFrom(s, i, b);
  return [...s.slice(0, i), ...trim(s, i, j, a, b), ...s.slice(j)];
}
