// Package sorted has the functions of src/lib.rs in Go, verified with Gobra.
//
// Specs and proof hints are Gobra annotations in comments (`//@ ...` and
// `/*@ ... @*/`), so this is plain Go to the Go toolchain. The specs are
// those of lean/Playground/Spec.lean and verus/lib.rs. `make gobra` runs
// Gobra with --overflow, which also checks every operation on machine
// integers for overflow. Arithmetic in specs uses `integer`, Gobra's
// unbounded ghost type.
//
// Workarounds for Gobra v26.09, each noted where it applies:
//   - "sorted" and "is the lower bound" are written out in every contract
//     instead of as ghost pure functions: a quantifier inside a pure
//     function crashes Gobra when --overflow is on.
//   - Gobra does not assume that unsigned values are >= 0, or that len(s)
//     fits in an int (gobra#192, gobra#1028): contracts say so.
//   - append crashes Gobra under --overflow (gobra#1132): InsertAt builds
//     the result with make and copy loops.
//   - Gobra's default backend (Silicon) times out on Isqrt's arithmetic:
//     it runs Z3 with the legacy arithmetic solver (smt.arith.solver 2),
//     which got far worse at nonlinear facts between Z3 4.8.7 and 4.16.0
//     (the version in Gobra v26.09). The Carbon backend (Boogie) is fine.
package sorted

/*@
// Arithmetic lemmas for Isqrt, each proved on its own in a small context:
// Z3 does not find these facts about products and division by itself.

// Division: q = n/m satisfies q*m <= n < q*m + m. The remainder's bounds
// come first, as in arith.LemmaDivMod: from them the rest is linear. Without
// them Z3 took anywhere from 1 s to over 15 minutes (EVALUATION.md).
ghost
requires 0 <= n && 0 < m
ensures n == (n / m) * m + n % m && 0 <= n % m && n % m < m
ensures (n / m) * m <= n && n < (n / m) * m + m
decreases
func LemmaDiv(n, m integer) {
	assert n == (n / m) * m + n % m
}

// 0 <= n/m <= n, so that n/m fits wherever n does. Without it, Z3
// sometimes fails to show that `n/mid` in Isqrt cannot overflow.
ghost
requires 0 <= n && 0 < m
ensures 0 <= n / m && n / m <= n
decreases
func LemmaDivBounds(n, m integer) {
	LemmaDiv(n, m)
	if n/m < 0 {
		LemmaMulLe(n/m+1, 0, m)
	}
	LemmaMulLe(1, m, n/m)
}

// x <= y implies x*z <= y*z, by induction on z.
ghost
requires x <= y && 0 <= z
ensures x * z <= y * z
decreases z
func LemmaMulLe(x, y, z integer) {
	if z > 0 {
		LemmaMulLe(x, y, z - 1)
		assert x * z == x * (z - 1) + x
		assert y * z == y * (z - 1) + y
	}
}

ghost
requires 0 <= n && 0 < m && m <= n / m
ensures m * m <= n
decreases
func LemmaSquareLe(n, m integer) {
	LemmaDiv(n, m)
	LemmaMulLe(m, n / m, m)
}

// q*m <= n < q*m + m and q < m give n < m*m; q stands for n/m, so that
// no division is in sight.
ghost
requires 0 < m && q + 1 <= m && n < q * m + m
ensures n < m * m
decreases
func LemmaSquareGtCore(n, m, q integer) {
	LemmaMulLe(q + 1, m, m)
	assert (q + 1) * m == q * m + m
}

ghost
requires 0 <= n && 0 < m && n / m < m
ensures n < m * m
decreases
func LemmaSquareGt(n, m integer) {
	LemmaDiv(n, m)
	LemmaSquareGtCore(n, m, n / m)
}

ghost
requires 0 <= n
ensures n < (n + 1) * (n + 1)
decreases
func LemmaSquareSucc(n integer) {
	LemmaMulLe(1, n + 1, n + 1)
}
@*/

// Isqrt returns the integer square root: the largest r with r*r <= n.
//
// @ requires 0 <= n
// @ ensures integer(r) * integer(r) <= integer(n)
// @ ensures integer(n) < (integer(r) + 1) * (integer(r) + 1)
// @ decreases
func Isqrt(n uint32) (r uint32) {
	lo := uint32(0)
	hi := n
	//@ LemmaSquareSucc(integer(n))
	//@ invariant 0 <= lo && lo <= hi && hi <= n
	//@ invariant integer(lo) * integer(lo) <= integer(n)
	//@ invariant integer(n) < (integer(hi) + 1) * (integer(hi) + 1)
	//@ decreases hi - lo
	for lo < hi {
		mid := hi - (hi-lo)/2
		// @ LemmaDivBounds(integer(n), integer(mid))
		if mid <= n/mid {
			//@ LemmaSquareLe(integer(n), integer(mid))
			lo = mid
		} else {
			//@ LemmaSquareGt(integer(n), integer(mid))
			hi = mid - 1
		}
	}
	return lo
}

// LowerBound returns the index of the first element >= x in the sorted
// slice a, or len(a).
//
// @ preserves acc(a, 1/4)
// @ requires len(a) <= maxInt
// @ requires forall i, j int :: { a[i], a[j] } 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]
// @ ensures 0 <= r && r <= len(a)
// @ ensures forall i int :: { a[i] } 0 <= i && i < r ==> a[i] < x
// @ ensures forall i int :: { a[i] } r <= i && i < len(a) ==> x <= a[i]
// @ decreases
func LowerBound(a []uint32, x uint32) (r int) {
	lo := 0
	hi := len(a)
	//@ invariant acc(a, 1/4)
	//@ invariant forall i, j int :: { a[i], a[j] } 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]
	//@ invariant 0 <= lo && lo <= hi && hi <= len(a)
	//@ invariant forall i int :: { a[i] } 0 <= i && i < lo ==> a[i] < x
	//@ invariant forall i int :: { a[i] } hi <= i && i < len(a) ==> x <= a[i]
	//@ decreases hi - lo
	for lo < hi {
		mid := lo + (hi-lo)/2
		v := a[mid]
		// Exact hit, and the first one: everything before mid is < x.
		// (Not `v == x && (mid == 0 || a[mid-1] < x)`: Gobra's overflow
		// check ignores the short circuit and rejects a[-1], gobra#816.)
		if v == x {
			if mid == 0 {
				return mid
			}
			if a[mid-1] < x {
				return mid
			}
		}
		if v < x {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

// InsertAt returns a new slice: v with x inserted at index pos.
//
// @ preserves acc(v, 1/4)
// @ requires 0 <= pos && pos <= len(v) && len(v) < MaxLen
// @ ensures acc(res) && len(res) == len(v) + 1
// @ ensures forall i int :: { res[i] } 0 <= i && i < pos ==> res[i] == v[i]
// @ ensures res[pos] == x
// @ ensures forall i int :: { res[i] } pos < i && i < len(res) ==> res[i] == v[i-1]
// @ decreases
func InsertAt(v []uint32, pos int, x uint32) (res []uint32) {
	res = make([]uint32, len(v)+1)
	//@ invariant acc(v, 1/4) && acc(res) && len(res) == len(v) + 1
	//@ invariant 0 <= i && i <= pos
	//@ invariant forall j int :: { res[j] } 0 <= j && j < i ==> res[j] == v[j]
	//@ decreases pos - i
	for i := 0; i < pos; i++ {
		res[i] = v[i]
	}
	res[pos] = x
	//@ invariant acc(v, 1/4) && acc(res) && len(res) == len(v) + 1
	//@ invariant pos <= i && i <= len(v)
	//@ invariant forall j int :: { res[j] } 0 <= j && j < pos ==> res[j] == v[j]
	//@ invariant res[pos] == x
	//@ invariant forall j int :: { res[j] } pos < j && j <= i ==> res[j] == v[j-1]
	//@ decreases len(v) - i
	for i := pos; i < len(v); i++ {
		res[i+1] = v[i]
	}
	return res
}

// MaxLen bounds the slices InsertSorted and InsertAt accept, so that
// len(v)+1 cannot overflow; verus/lib.rs and Spec.lean have the same bound.
const MaxLen = 1 << 40

const maxInt = 1<<63 - 1

// InsertSorted returns a new slice: the sorted slice v with x inserted in
// its place.
//
// @ preserves acc(v, 1/2)
// @ requires len(v) < MaxLen
// @ requires forall i, j int :: { v[i], v[j] } 0 <= i && i <= j && j < len(v) ==> v[i] <= v[j]
// @ ensures acc(res) && len(res) == len(v) + 1
// @ ensures forall i, j int :: { res[i], res[j] } 0 <= i && i <= j && j < len(res) ==> res[i] <= res[j]
// @ ensures exists k int :: 0 <= k && k <= len(v) && res[k] == x &&
// @ 	(forall i int :: { v[i] } 0 <= i && i < k ==> v[i] < x && res[i] == v[i]) &&
// @ 	(forall i int :: { v[i] } k <= i && i < len(v) ==> x <= v[i] && res[i+1] == v[i])
// @ decreases
func InsertSorted(v []uint32, x uint32) (res []uint32) {
	pos := LowerBound(v, x)
	res = InsertAt(v, pos, x)
	//@ assert forall i int :: { res[i] } 0 <= i && i < pos ==> res[i] == v[i] && v[i] < x
	//@ assert forall i int :: { res[i] } pos < i && i < len(res) ==> res[i] == v[i-1] && x <= v[i-1]
	//@ assert forall i int :: { v[i] } pos <= i && i < len(v) ==> res[i+1] == v[i]
	//@ assert forall i int :: { v[i] } 0 <= i && i < pos ==> res[i] == v[i]
	return res
}
