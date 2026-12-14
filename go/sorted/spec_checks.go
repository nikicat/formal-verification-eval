package sorted

// Checks on the specs themselves (see lean/Playground/SpecChecks.lean):
//
//  1. Uniqueness: each spec allows exactly one answer, so a spec that got
//     looser would break these lemmas.
//  2. Spec tests: Gobra verifies a call using only the callee's contract,
//     not its body. So `r := LowerBound([]uint32{3, 3, 3}, 3)` followed by
//     `assert r == 0` proves that the spec alone forces the answer 0, and
//     rules out 1, the answer PR #1 returned. TestSpecChecks also runs
//     these functions.
//
// The slices are built with make and one assignment per element: a slice
// literal crashes Gobra v26.09 under --overflow ("Logic error: Unexpected
// case reached", the same error as append in gobra#1132), and a parallel
// assignment makes verification several times slower.
//
// There is no spec test for InsertSorted: using its postcondition means
// naming the k in "exists k" (`var k int :| ...`), and Gobra (Carbon)
// timed out on that. LowerBound's tests and LowerBoundSpecUnique already
// pin down k, and InsertAt's contract fixes every element of the result.

/*@
// At most one r has r² <= n < (r+1)².
ghost
requires 0 <= r && 0 <= r2
requires r*r <= n && n < (r+1)*(r+1)
requires r2*r2 <= n && n < (r2+1)*(r2+1)
ensures r == r2
decreases
func IsqrtSpecUnique(n, r, r2 integer) {
	if r < r2 {
		LemmaMulLe(r+1, r2, r+1)
		LemmaMulLe(r+1, r2, r2)
	} else if r2 < r {
		LemmaMulLe(r2+1, r, r2+1)
		LemmaMulLe(r2+1, r, r)
	}
}

// At most one index splits s into elements < x, then elements >= x.
ghost
requires 0 <= r && r <= len(s)
requires forall i int :: { s[i] } 0 <= i && i < r ==> s[i] < x
requires forall i int :: { s[i] } r <= i && i < len(s) ==> x <= s[i]
requires 0 <= r2 && r2 <= len(s)
requires forall i int :: { s[i] } 0 <= i && i < r2 ==> s[i] < x
requires forall i int :: { s[i] } r2 <= i && i < len(s) ==> x <= s[i]
ensures r == r2
decreases
func LowerBoundSpecUnique(s seq[uint32], x uint32, r, r2 int) {
	if r < r2 {
		assert s[r] < x
	} else if r2 < r {
		assert s[r2] < x
	}
}
@*/

// specTestIsqrt: the spec of Isqrt forces Isqrt(131072) == 362.
//
// @ decreases
func specTestIsqrt() uint32 {
	r := Isqrt(131072)
	// @ IsqrtSpecUnique(131072, integer(r), 362)
	// @ assert r == 362
	return r
}

// specTestLowerBound: the spec of LowerBound forces the first copy among
// duplicates (PR #1 returned a later one), and len(a) when x is above every
// element (demo/ returned len - 1).
//
// @ decreases
func specTestLowerBound() (r1, r2 int) {
	a := make([]uint32, 3)
	a[0] = 3
	a[1] = 3
	a[2] = 3
	r1 = LowerBound(a, 3)
	// @ assert a[0] == 3
	// @ assert r1 == 0
	b := make([]uint32, 3)
	b[0] = 1
	b[1] = 3
	b[2] = 5
	r2 = LowerBound(b, 9)
	// @ assert b[2] == 5
	// @ assert r2 == 3
	return r1, r2
}
