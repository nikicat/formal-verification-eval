package demo

// The planted bugs of demo/src/barrett.rs and demo/src/montgomery.rs, under
// the specs and lemmas of go/arith. EXPECTED TO FAIL with one error each:
// - Barrett rounds m = 2^32 / q up, which breaks the reducer's invariant
//   (m·q <= 2^32) whenever q does not divide 2^32;
// - Montgomery stops Newton's iteration after three steps, so qinv is right
//   mod 2^24 only, and the proof that it is -q⁻¹ mod 2^32 fails.

import "github.com/nikicat/formal-verification-eval/go/arith"

// The lemmas are ghost code, which Go does not see; this keeps the import.
var _ = arith.NewBarrett

type Barrett struct {
	q uint32
	m uint64
}

/*@
ghost
decreases
pure func (b Barrett) Inv() bool {
	return 1 < b.q && b.q <= 4294967295 && 0 <= b.m &&
		integer(b.m)*integer(b.q) <= 4294967296 && 4294967296 < (integer(b.m)+1)*integer(b.q)
}
@*/

// NewBarrett, as first written: m rounded up.
//
// @ requires 1 < q && q <= 4294967295
// @ ensures b.Inv() && b.q == q
// @ decreases
func NewBarrett(q uint32) (b Barrett) {
	m := (uint64(0x100000000) + uint64(q) - 1) / uint64(q)
	//@ arith.LemmaDivMod(4294967296+integer(q)-1, integer(q))
	return Barrett{q: q, m: m}
}

type Montgomery struct {
	q    uint32
	qinv uint32
}

/*@
ghost
decreases
pure func (m Montgomery) Inv() bool {
	return 1 < m.q && m.q < 2147483648 && 0 <= m.qinv && m.qinv <= 4294967295 &&
		(integer(m.q)*integer(m.qinv)+1)%4294967296 == 0
}
@*/

// @ requires 0 <= a && a <= 4294967295 && 0 <= b && b <= 4294967295
// @ ensures 0 <= r && r <= 4294967295
// @ ensures integer(r) == (integer(a)*integer(b)) % 4294967296
// @ decreases
func mulMod(a, b uint32) (r uint32) {
	//@ arith.LemmaMulLe(integer(a), 4294967295, integer(b))
	//@ arith.LemmaMulLe(integer(b), 4294967295, 4294967295)
	p := uint64(a) * uint64(b)
	//@ arith.LemmaDivMod(integer(p), 4294967296)
	return uint32(p % 0x100000000)
}

// @ requires 0 <= a && a <= 4294967295 && 0 <= b && b <= 4294967295
// @ ensures 0 <= r && r <= 4294967295
// @ ensures integer(r) == (integer(a)+4294967296-integer(b)) % 4294967296
// @ decreases
func subMod(a, b uint32) (r uint32) {
	s := uint64(a) + 0x100000000 - uint64(b)
	//@ arith.LemmaDivMod(integer(s), 4294967296)
	return uint32(s % 0x100000000)
}

// @ requires 0 <= q && q <= 4294967295 && 0 <= x && x <= 4294967295
// @ ensures 0 <= r && r <= 4294967295
// @ ensures integer(r) == (integer(x)*((2+4294967296-(integer(q)*integer(x))%4294967296)%4294967296))%4294967296
// @ decreases
func newtonStep(q, x uint32) (r uint32) {
	return mulMod(x, subMod(2, mulMod(q, x)))
}

// NewMontgomery, as first written: three Newton steps.
//
// @ requires 1 < q && q < 2147483648 && q%2 == 1
// @ ensures m.Inv() && m.q == q
// @ decreases
func NewMontgomery(q uint32) (m Montgomery) {
	//@ ghost var Q integer = integer(q)
	//@ arith.LemmaDivMod(Q, 2)
	//@ ghost var h integer = arith.LemmaOddSquare(Q, Q/2)
	x0 := q
	x1 := newtonStep(q, x0)
	//@ ghost var a1 integer = arith.LemmaNewton(Q, integer(x0), h, 8, 1, 64, 67108864, integer(x1))
	x2 := newtonStep(q, x1)
	//@ ghost var a2 integer = arith.LemmaNewton(Q, integer(x1), a1, 64, 1, 4096, 1048576, integer(x2))
	x3 := newtonStep(q, x2)
	//@ ghost var a3 integer = arith.LemmaNewton(Q, integer(x2), a2, 4096, 1, 16777216, 256, integer(x3))
	qinv := subMod(0, x3)
	//@ arith.LemmaNegate(Q, integer(x3), a3, integer(qinv))
	return Montgomery{q: q, qinv: qinv}
}
