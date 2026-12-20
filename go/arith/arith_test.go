package arith

import (
	"math/rand"
	"testing"
)

// Moduli: small ones, the NTT primes of Kyber and Dilithium, and the
// largest each reducer takes.
var barrettModuli = []uint32{2, 3, 7, 3329, 8380417, 1<<31 - 1, 1<<32 - 1}
var montgomeryModuli = []uint32{3, 5, 7, 11, 13, 3329, 8380417, 1<<31 - 1}

func TestBarrett(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for _, q := range barrettModuli {
		b := NewBarrett(q)
		for _, x := range append([]uint32{0, 1, q - 1, q, 1<<32 - 1}, randoms(r, 100000)...) {
			if got := b.Reduce(x); got != x%q {
				t.Fatalf("Barrett(%d).Reduce(%d) = %d, want %d", q, x, got, x%q)
			}
		}
	}
}

func TestMontgomery(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for _, q := range montgomeryModuli {
		m := NewMontgomery(q)
		if q*m.qinv != 1<<32-1 {
			t.Fatalf("q=%d: q*qinv = %d, want -1 mod 2^32", q, q*m.qinv)
		}
		for i := 0; i < 100000; i++ {
			tt := r.Uint64() % (uint64(q) << 32)
			got := m.Reduce(tt)
			if got >= q || (uint64(got)<<32)%uint64(q) != tt%uint64(q) {
				t.Fatalf("Montgomery(%d).Reduce(%d) = %d", q, tt, got)
			}
		}
	}
}

func randoms(r *rand.Rand, n int) []uint32 {
	xs := make([]uint32, n)
	for i := range xs {
		xs[i] = r.Uint32()
	}
	return xs
}
