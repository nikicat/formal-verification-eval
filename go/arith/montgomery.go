package arith

// Montgomery reduction modulo an odd q < 2^31, with R = 2^32, as in
// src/montgomery.rs. The specs are those of verus/: qinv = -q⁻¹ mod R, and
// Reduce(t) = t·R⁻¹ mod q, stated as (r·R) mod q == t mod q.
//
// Every congruence in the proof is a written-out multiplier (q·x = 1 + a·M),
// as in the Dafny proof of ts/src/arith.ts; there is no modular arithmetic
// library to lean on.

/*@
// a == c + k*b, both non-negative, gives a % b == c % b.
ghost
requires 0 < b && 0 <= a && 0 <= c && a == c+k*b
ensures a%b == c%b
decreases
func LemmaSameMod(a, c, k, b integer) {
	LemmaDivMod(c, b)
	assert a == (c/b+k)*b+c%b
	LemmaUnique(a, b, c/b+k, c%b)
}

// The algebra of one Newton step, with every quotient named:
// P = q*x = 1 + a*M, w = P - d*R, v = R + 2 - w - j*R, y = x*v, x2 = y - e*R.
// Then q*x2 = 1 + a2*N, for any N that divides both M*M and R.
ghost
requires P == q*x && P == 1+a*M
requires w == P-d*4294967296 && v == 4294967296+2-w-j*4294967296
requires y == x*v && x2 == y-e*4294967296
requires M*M == c*N && 4294967296 == kk*N
ensures q*x2 == 1+a2*N
decreases
func LemmaNewtonAlgebra(q, x, P, a, M, w, d, v, j, y, x2, e, c, N, kk integer) (a2 integer) {
	var R integer = 4294967296
	var g integer = P*(d+1-j) - q*e
	assert q*x2 == q*y-(q*e)*R
	assert q*y == P*v
	assert v == (2-P)+(d+1-j)*R
	assert P*v == P*(2-P)+(P*(d+1-j))*R
	var aM integer = a * M
	assert P*(2-P) == 1-aM*aM
	assert aM*aM == (a*a)*(M*M)
	assert (a*a)*(M*M) == (a*a*c)*N
	assert g*R == (g*kk)*N
	a2 = g*kk - a*a*c
	assert q*x2 == 1+g*R-(a*a*c)*N
}
@*/

// mulMod returns a*b mod 2^32: Go's wrapping uint32 product.
//
// @ requires 0 <= a && a <= 4294967295 && 0 <= b && b <= 4294967295
// @ ensures 0 <= r && r <= 4294967295
// @ ensures integer(r) == (integer(a)*integer(b)) % 4294967296
// @ decreases
func mulMod(a, b uint32) (r uint32) {
	//@ LemmaMulLe(integer(a), 4294967295, integer(b))
	//@ LemmaMulLe(integer(b), 4294967295, 4294967295)
	p := uint64(a) * uint64(b)
	//@ LemmaDivMod(integer(p), 4294967296)
	return uint32(p % 0x100000000)
}

// subMod returns a-b mod 2^32: Go's wrapping uint32 difference.
//
// @ requires 0 <= a && a <= 4294967295 && 0 <= b && b <= 4294967295
// @ ensures 0 <= r && r <= 4294967295
// @ ensures integer(r) == (integer(a)+4294967296-integer(b)) % 4294967296
// @ decreases
func subMod(a, b uint32) (r uint32) {
	s := uint64(a) + 0x100000000 - uint64(b)
	//@ LemmaDivMod(integer(s), 4294967296)
	return uint32(s % 0x100000000)
}

// newtonStep is x·(2 - q·x) mod 2^32: one step of Newton's iteration for
// the inverse of q, which doubles the bits that are right.
//
// @ requires 0 <= q && q <= 4294967295 && 0 <= x && x <= 4294967295
// @ ensures 0 <= r && r <= 4294967295
// @ ensures integer(r) == (integer(x)*((2+4294967296-(integer(q)*integer(x))%4294967296)%4294967296))%4294967296
// @ decreases
func newtonStep(q, x uint32) (r uint32) {
	return mulMod(x, subMod(2, mulMod(q, x)))
}

/*@
// Newton's step on the numbers: if q*x = 1 + a*M, then q*x2 = 1 + a2*N.
ghost
requires 0 < q && q < 4294967296 && 0 <= x && x < 4294967296
requires q*x == 1+a*M && 0 < N && M*M == c*N && 4294967296 == kk*N
requires x2 == (x*((2+4294967296-(q*x)%4294967296)%4294967296))%4294967296
ensures q*x2 == 1+a2*N
decreases
func LemmaNewton(q, x, a, M, c, N, kk, x2 integer) (a2 integer) {
	var R integer = 4294967296
	var P integer = q * x
	LemmaMulLe(0, q, x)
	LemmaDivMod(P, R)
	var w integer = P % R
	var d integer = P / R
	var v0 integer = 2 + R - w
	LemmaDivMod(v0, R)
	var v integer = v0 % R
	var j integer = v0 / R
	var y integer = x * v
	LemmaMulLe(0, x, v)
	LemmaDivMod(y, R)
	var e integer = y / R
	assert x2 == y-e*R
	a2 = LemmaNewtonAlgebra(q, x, P, a, M, w, d, v, j, y, x2, e, c, N, kk)
}
@*/

// Montgomery reduces modulo a fixed odd q < 2^31.
type Montgomery struct {
	q    uint32
	qinv uint32
}

/*@
// q is odd and below 2^31, and q·qinv ≡ -1 (mod 2^32).
ghost
decreases
pure func (m Montgomery) Inv() bool {
	return 1 < m.q && m.q < 2147483648 && 0 <= m.qinv && m.qinv <= 4294967295 &&
		(integer(m.q)*integer(m.qinv)+1)%4294967296 == 0
}
@*/

// NewMontgomery returns a reducer modulo q.
//
// @ requires 1 < q && q < 2147483648 && q%2 == 1
// @ ensures m.Inv() && m.q == q
// @ decreases
func NewMontgomery(q uint32) (m Montgomery) {
	//@ ghost var Q integer = integer(q)
	//@ ghost var j integer = Q / 2
	//@ LemmaDivMod(Q, 2)
	//@ ghost var h integer = LemmaOddSquare(Q, j)
	x0 := q // q·q ≡ 1 (mod 8) for odd q
	x1 := newtonStep(q, x0) // mod 2^6
	//@ ghost var a1 integer = LemmaNewton(Q, integer(x0), h, 8, 1, 64, 67108864, integer(x1))
	x2 := newtonStep(q, x1) // mod 2^12
	//@ ghost var a2 integer = LemmaNewton(Q, integer(x1), a1, 64, 1, 4096, 1048576, integer(x2))
	x3 := newtonStep(q, x2) // mod 2^24
	//@ ghost var a3 integer = LemmaNewton(Q, integer(x2), a2, 4096, 1, 16777216, 256, integer(x3))
	x4 := newtonStep(q, x3) // mod 2^48, so mod 2^32
	//@ ghost var a4 integer = LemmaNewton(Q, integer(x3), a3, 16777216, 65536, 4294967296, 1, integer(x4))
	qinv := subMod(0, x4)
	//@ LemmaNegate(Q, integer(x4), a4, integer(qinv))
	return Montgomery{q: q, qinv: qinv}
}

/*@
// For odd q = 2j + 1, q·q = 1 + 8h: j·(j + 1) is even.
ghost
requires q == 2*j+1 && 0 <= j
ensures q*q == 1+h*8
decreases
func LemmaOddSquare(q, j integer) (h integer) {
	assert q*q == 4*(j*(j+1))+1
	if j%2 == 0 {
		LemmaDivMod(j, 2)
		var i integer = j / 2
		assert j == 2*i
		h = i * (j + 1)
		assert j*(j+1) == 2*h
	} else {
		LemmaDivMod(j+1, 2)
		var i integer = (j + 1) / 2
		assert j+1 == 2*i
		h = j * i
		assert j*(j+1) == 2*h
	}
}

// q·x4 = 1 + a·R and qinv = (R - x4) mod R give q·qinv + 1 ≡ 0 (mod R).
ghost
requires 0 < q && 0 <= x4 && x4 < 4294967296 && q*x4 == 1+a*4294967296
requires qinv == (0+4294967296-x4)%4294967296
ensures (q*qinv+1)%4294967296 == 0
decreases
func LemmaNegate(q, x4, a, qinv integer) {
	var R integer = 4294967296
	LemmaDivMod(R-x4, R)
	var f integer = (R - x4) / R
	assert qinv == (R-x4)-f*R
	assert q*qinv == q*R-q*x4-(q*f)*R
	assert q*qinv+1 == (q-a-q*f)*R
	LemmaMulLe(0, q, qinv)
	LemmaUnique(q*qinv+1, R, q-a-q*f, 0)
}

// Reduce's arithmetic: s = t + m·q is a multiple of R, u = s / R < 2q, and
// u·R ≡ t (mod q).
ghost
requires 1 < q && q < 2147483648 && 0 <= qinv && qinv < 4294967296 && (q*qinv+1)%4294967296 == 0
requires 0 <= t && t < q*4294967296
requires m == ((t%4294967296)*qinv)%4294967296 && s == t+m*q && u == s/4294967296
ensures s == u*4294967296 && 0 <= u && u < 2*q
ensures s%q == t%q
decreases
func LemmaReduce(q, qinv, t, m, s, u integer) {
	var R integer = 4294967296
	LemmaDivMod(t, R)
	var tr integer = t % R
	LemmaMulLe(0, q, qinv)
	LemmaDivMod(q*qinv+1, R)
	var b integer = (q*qinv + 1) / R
	assert q*qinv == b*R-1
	LemmaMulLe(0, tr, qinv)
	LemmaDivMod(tr*qinv, R)
	var c integer = (tr * qinv) / R
	assert m == tr*qinv-c*R
	// s = R·(t/R + tr·b - c·q)
	var u0 integer = t/R + tr*b - c*q
	LemmaReduceAlgebra(q, qinv, t, tr, m, s, b, c, u0)
	LemmaMulLe(0, m, q)
	LemmaUnique(s, R, u0, 0)
	LemmaMulLe(m, R-1, q)
	if u >= 2*q {
		LemmaMulLe(2*q, u, R)
	}
	LemmaSameMod(s, t, m, q)
	LemmaModOfMul(m, q)
}

ghost
requires t == (t/4294967296)*4294967296+tr && q*qinv == b*4294967296-1
requires m == tr*qinv-c*4294967296 && s == t+m*q && u0 == t/4294967296+tr*b-c*q
ensures s == u0*4294967296
decreases
func LemmaReduceAlgebra(q, qinv, t, tr, m, s, b, c, u0 integer) {
	var R integer = 4294967296
	assert m*q == tr*(q*qinv)-(c*q)*R
	assert tr*(q*qinv) == (tr*b)*R-tr
	assert s == (t/R)*R+tr+(tr*b)*R-tr-(c*q)*R
}

// Reduce's result, stated about r itself, so that the postcondition's term
// (r·R) mod q is the one proved here: s = u·R ≡ t (mod q), and r is u, or
// u - q when u >= q.
ghost
requires 0 < q && s == u*4294967296 && s%q == t%q && 0 <= u && u < 2*q
requires (u < q && r == u) || (q <= u && r == u-q)
ensures 0 <= r && r < q && (r*4294967296)%q == t%q
decreases
func LemmaReduceResult(q, t, s, u, r integer) {
	if q <= u {
		LemmaSameMod(s, r*4294967296, 4294967296, q)
	}
}

// A multiple of b leaves no remainder.
ghost
requires 0 <= k && 0 < b
ensures (k*b)%b == 0
decreases
func LemmaModOfMul(k, b integer) {
	LemmaMulLe(0, k, b)
	LemmaUnique(k*b, b, k, 0)
}
@*/

// Reduce returns t·2^-32 mod q, for t < q·2^32.
//
// @ requires m.Inv() && 0 <= t && integer(t) < integer(m.q)*4294967296
// @ ensures 0 <= r && r < m.q
// @ ensures (integer(r)*4294967296)%integer(m.q) == integer(t)%integer(m.q)
// @ decreases
func (m Montgomery) Reduce(t uint64) (r uint32) {
	k := mulMod(uint32(t%0x100000000), m.qinv)
	//@ LemmaMulLe(integer(k), 4294967295, integer(m.q))
	s := t + uint64(k)*uint64(m.q)
	u := uint32(s / 0x100000000)
	//@ LemmaReduce(integer(m.q), integer(m.qinv), integer(t), integer(k), integer(s), integer(u))
	if u >= m.q {
		r = u - m.q
	} else {
		r = u
	}
	//@ LemmaReduceResult(integer(m.q), integer(t), integer(s), integer(u), integer(r))
	return r
}
