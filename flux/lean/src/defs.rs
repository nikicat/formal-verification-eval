// The vocabulary of the specs, all in one `defs!` at the crate root: Lean
// then sees these names as they are. (A second `defs!` in the same module
// makes this Flux generate a file name that Lean refuses.)
defs! {
    use crate::interval_set::Range;

    // The elements of a vector, as a function of the index. Lean defines
    // these three. Flux's built-in `Map` would do for `Arr<int>`; for
    // `Arr<Range>` this Flux forgets an import in the Lean it writes.
    opaque sort Arr<T>;
    fn get<T>(a: Arr<T>, i: int) -> T;
    fn put<T>(a: Arr<T>, i: int, x: T) -> Arr<T>;

    fn sorted(a: Arr<int>, n: int) -> bool {
        forall i { forall j { 0 <= i && i <= j && j < n => get(a, i) <= get(a, j) } }
    }
    // `r` is the lower bound of `x`.
    fn first_ge(a: Arr<int>, n: int, x: int, r: int) -> bool {
        0 <= r && r <= n
        && forall i { 0 <= i && i < r => get(a, i) < x }
        && forall i { r <= i && i < n => x <= get(a, i) }
    }
    // `new` is `old` with `x` inserted at `p`.
    fn inserted(old: Arr<int>, new: Arr<int>, n: int, x: int, p: int) -> bool {
        get(new, p) == x
        && forall i { 0 <= i && i < p => get(new, i) == get(old, i) }
        && forall i { p <= i && i < n => get(new, i + 1) == get(old, i) }
    }

    fn lo(s: Arr<Range>, i: int) -> int { get(s, i).lo }
    fn hi(s: Arr<Range>, i: int) -> int { get(s, i).hi }

    // The invariants of `IntervalSet`: no empty range; sorted, and with a gap
    // between neighbours.
    fn valid(s: Arr<Range>, n: int) -> bool {
        forall i { 0 <= i && i < n => lo(s, i) < hi(s, i) }
        && forall i { 0 <= i && i < n - 1 => hi(s, i) < lo(s, i + 1) }
    }
    fn mem(s: Arr<Range>, n: int, x: int) -> bool {
        exists i { 0 <= i && i < n && lo(s, i) <= x && x < hi(s, i) }
    }
    // `r` is the first range that ends at `x` or later.
    fn first_ending(s: Arr<Range>, n: int, x: int, r: int) -> bool {
        0 <= r && r <= n
        && forall i { 0 <= i && i < r => hi(s, i) < x }
        && forall i { r <= i && i < n => x <= hi(s, i) }
    }
    // `[l, h)` is `[a, b)` with the ranges `i..j` merged into it, and touches
    // neither neighbour.
    fn merged(s: Arr<Range>, n: int, i: int, a: int, b: int, l: int, h: int, j: int) -> bool {
        i <= j && j <= n && l <= a && b <= h
        && (0 < i => hi(s, i - 1) < l)
        && (j < n => h < lo(s, j))
        && forall x { (l <= x && x < h) == ((a <= x && x < b) || exists k { i <= k && k < j && lo(s, k) <= x && x < hi(s, k) }) }
    }
    // `o` is `s[..i]`, then `m`, then `s[j..]`.
    fn spliced(s: Arr<Range>, n: int, i: int, m: Arr<Range>, c: int, j: int, o: Arr<Range>, l: int) -> bool {
        l == i + c + (n - j)
        && forall k { 0 <= k && k < i => get(o, k) == get(s, k) }
        && forall k { 0 <= k && k < c => get(o, i + k) == get(m, k) }
        && forall k { j <= k && k < n => get(o, i + c + (k - j)) == get(s, k) }
    }
    // `j` is the first range from `i` on that starts at `b` or later.
    fn first_starting(s: Arr<Range>, n: int, i: int, b: int, j: int) -> bool {
        i <= j && j <= n
        && forall k { i <= k && k < j => lo(s, k) < b }
        && (j < n => b <= lo(s, j))
    }
    fn b2i(b: bool) -> int { if b { 1 } else { 0 } }
    // `m` is what is left of the ranges `i..j` outside `[a, b)`: at most two.
    fn trimmed(s: Arr<Range>, i: int, j: int, a: int, b: int, m: Arr<Range>, c: int) -> bool {
        let l = i < j && lo(s, i) < a;
        let r = i < j && b < hi(s, j - 1);
        c == b2i(l) + b2i(r)
        && (l => (lo(m, 0) == lo(s, i) && hi(m, 0) == a))
        && (r => (lo(m, b2i(l)) == b && hi(m, b2i(l)) == hi(s, j - 1)))
    }
}
