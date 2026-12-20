// Package arith has Barrett and Montgomery reduction of src/barrett.rs and
// src/montgomery.rs in Go, verified with Gobra (task Tgyg0j).
//
// The specs are those of verus/: Reduce returns x mod q. `make gobra` runs
// Gobra with --overflow, so every operation on machine integers is checked
// for overflow; Go's wrapping uint32 multiplication is then written as a
// uint64 product reduced mod 2^32. Arithmetic in specs and lemmas uses
// `integer`, Gobra's unbounded ghost type.
//
// Workarounds for Gobra v26.09, each noted where it applies (see also
// go/sorted): it cannot parse digit separators (0x1_0000_0000); it does not
// relate `>>` to division, so shifts are written as divisions; it knows
// neither bound of an unsigned value (gobra#192), so contracts state them;
// and a lemma with several nonlinear steps ran for over 10 minutes until it
// was split into lemmas of one or two steps each.
package arith

/*@
// x <= y implies x*z <= y*z, by induction on z.
ghost
requires x <= y && 0 <= z
ensures x * z <= y * z
decreases z
func LemmaMulLe(x, y, z integer) {
	if z > 0 {
		LemmaMulLe(x, y, z-1)
		assert x*z == x*(z-1)+x
		assert y*z == y*(z-1)+y
	}
}

// Euclid: a = (a / b) * b + a % b, with 0 <= a % b < b.
ghost
requires 0 <= a && 0 < b
ensures a == (a/b)*b+a%b && 0 <= a%b && a%b < b
ensures (a/b)*b <= a && a < (a/b+1)*b
decreases
func LemmaDivMod(a, b integer) {
	assert a == (a/b)*b+a%b
}

// The quotient and remainder are unique.
ghost
requires 0 < b && 0 <= a && a == d*b+r && 0 <= r && r < b
ensures a/b == d && a%b == r
decreases
func LemmaUnique(a, b, d, r integer) {
	LemmaDivMod(a, b)
	z := d - a/b
	assert z*b == a%b-r
	if z >= 1 {
		LemmaMulLe(1, z, b)
	} else if z <= -1 {
		LemmaMulLe(z, -1, b)
	}
}

// a*c < b*c with c > 0 implies a < b.
ghost
requires 0 < c && a*c < b*c
ensures a < b
decreases
func LemmaMulLtCancel(a, b, c integer) {
	if a >= b {
		LemmaMulLe(b, a, c)
	}
}

// The facts about Barrett's estimate quot = (x*m) / 2^32 that the bounds use.
ghost
requires 1 < q && q < 4294967296 && 0 <= m && m*q <= 4294967296 && 4294967296 < (m+1)*q
requires 0 <= x && x < 4294967296 && quot == (x*m)/4294967296
ensures 0 <= quot && quot*4294967296 <= x*m && x*m < quot*4294967296+4294967296
decreases
func LemmaBarrettQuot(q, m, x, quot integer) {
	LemmaMulLe(0, x, m)
	LemmaDivMod(x*m, 4294967296)
	if quot < 0 {
		LemmaMulLe(quot+1, 0, 4294967296)
	}
}

// Lower bound: quot*q*R <= x*m*q <= x*R, so quot*q <= x.
ghost
requires 1 < q && 0 <= m && m*q <= 4294967296 && 0 <= x
requires 0 <= quot && quot*4294967296 <= x*m
ensures quot*q <= x
decreases
func LemmaBarrettLower(q, m, x, quot integer) {
	var R integer = 4294967296
	var a integer = quot * R
	var b integer = x * m
	LemmaMulLe(a, b, q)
	assert a*q == (quot*q)*R
	assert b*q == (m*q)*x
	LemmaMulLe(m*q, R, x)
	assert (quot*q)*R <= x*R
	if quot*q > x {
		LemmaMulLe(x+1, quot*q, R)
	}
}

// Upper bound: (x - quot*q)*R = e*q + x*f, with e < R and f < q, so it is
// below 2*q*R.
ghost
requires 1 < q && q < 4294967296 && 0 <= m && m*q <= 4294967296 && 4294967296 < (m+1)*q
requires 0 <= x && x < 4294967296
requires 0 <= quot && quot*4294967296 <= x*m && x*m < quot*4294967296+4294967296
ensures x-quot*q < 2*q
decreases
func LemmaBarrettUpper(q, m, x, quot integer) {
	var R integer = 4294967296
	var e integer = x*m - quot*R
	var f integer = R - m*q
	assert 0 <= e && e < R
	assert (m+1)*q == m*q+q
	assert 0 <= f && f < q
	LemmaUpperIdentity(q, m, x, quot, e, f)
	LemmaMulLe(e, R-1, q)
	LemmaMulLe(f, q-1, x)
	LemmaMulLe(x, R-1, q-1)
	assert (R-1)*q+(R-1)*(q-1) < 2*q*R
	assert (x-quot*q)*R < (2*q)*R
	LemmaMulLtCancel(x-quot*q, 2*q, R)
}

// (x - quot*q)*R == e*q + x*f, for e = x*m - quot*R and f = R - m*q.
ghost
requires e == x*m-quot*4294967296 && f == 4294967296-m*q
ensures (x-quot*q)*4294967296 == e*q+x*f
decreases
func LemmaUpperIdentity(q, m, x, quot, e, f integer) {
	var R integer = 4294967296
	assert e*q == (x*m)*q-(quot*R)*q
	assert x*f == x*R-x*(m*q)
	assert (x*m)*q == x*(m*q)
	assert (quot*R)*q == (quot*q)*R
}

// Barrett's estimate is off by at most one q.
ghost
requires 1 < q && q < 4294967296 && 0 <= m && m*q <= 4294967296 && 4294967296 < (m+1)*q
requires 0 <= x && x < 4294967296 && quot == (x*m)/4294967296
ensures 0 <= quot*q && quot*q <= x && x-quot*q < 2*q
decreases
func LemmaBarrett(q, m, x, quot integer) {
	LemmaBarrettQuot(q, m, x, quot)
	LemmaMulLe(0, quot, q)
	LemmaBarrettLower(q, m, x, quot)
	LemmaBarrettUpper(q, m, x, quot)
}
@*/

// Barrett reduces uint32 values modulo a fixed q > 1.
type Barrett struct {
	q uint32
	m uint64
}

/*@
// The fields hold q > 1 and m = floor(2^32 / q).
ghost
decreases
pure func (b Barrett) Inv() bool {
	return 1 < b.q && b.q <= 4294967295 && 0 <= b.m &&
		integer(b.m)*integer(b.q) <= 4294967296 && 4294967296 < (integer(b.m)+1)*integer(b.q)
}
@*/

// NewBarrett returns a reducer modulo q.
//
// @ requires 1 < q && q <= 4294967295
// @ ensures b.Inv() && b.q == q
// @ decreases
func NewBarrett(q uint32) (b Barrett) {
	m := uint64(0x100000000) / uint64(q) // not 0x1_0000_0000: Gobra v26.09 cannot parse it
	//@ LemmaDivMod(4294967296, integer(q))
	return Barrett{q: q, m: m}
}

// Reduce returns x mod q.
//
// @ requires b.Inv() && 0 <= x && x <= 4294967295
// @ ensures integer(r) == integer(x) % integer(b.q)
// @ decreases
func (b Barrett) Reduce(x uint32) (r uint32) {
	//@ LemmaMulLe(integer(x), 4294967295, integer(b.m))
	//@ LemmaMulLe(integer(b.m), 4294967296, 4294967295)
	xm := uint64(x) * b.m
	//@ assert integer(xm) == integer(x) * integer(b.m)
	quot := uint32(xm / 0x100000000) // not xm >> 32: Gobra does not relate >> to division
	//@ assert integer(quot) == integer(xm) / 4294967296
	//@ LemmaBarrett(integer(b.q), integer(b.m), integer(x), integer(quot))
	r = x - quot*b.q
	if r >= b.q {
		r -= b.q
		//@ LemmaUnique(integer(x), integer(b.q), integer(quot)+1, integer(r))
	} else {
		//@ LemmaUnique(integer(x), integer(b.q), integer(quot), integer(r))
	}
	return r
}
