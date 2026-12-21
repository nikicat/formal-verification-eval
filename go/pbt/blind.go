package pbt

// Property-based checks written from SPEC.md alone. See NOTES.md.

import (
	"fmt"
	"math"
	"slices"

	"github.com/nikicat/formal-verification-eval/go/intervalset"
	"pgregory.net/rapid"
)

const maxU32 = math.MaxUint32

func clampU32(v int64) uint32 {
	if v < 0 {
		return 0
	}
	if v > maxU32 {
		return maxU32
	}
	return uint32(v)
}

// edgyU32 is biased towards 0 and small values, the top of the range,
// powers of two and their neighbours, and uniformly random values.
func edgyU32() *rapid.Generator[uint32] {
	uniform := rapid.Custom(func(t *rapid.T) uint32 {
		// Assemble from two halves so that large values are as likely as small.
		hi := rapid.Uint32Range(0, 0xffff).Draw(t, "hi")
		lo := rapid.Uint32Range(0, 0xffff).Draw(t, "lo")
		return hi<<16 | lo
	})
	return rapid.OneOf(
		rapid.Uint32Range(0, 63),
		rapid.Uint32Range(maxU32-63, maxU32),
		rapid.Custom(func(t *rapid.T) uint32 {
			k := rapid.IntRange(0, 31).Draw(t, "k")
			d := rapid.Int64Range(-2, 2).Draw(t, "d")
			return clampU32(int64(1)<<k + d)
		}),
		uniform, uniform, rapid.Uint32(),
	)
}

// ---- Isqrt ----

func isqrtInput() *rapid.Generator[uint32] {
	square := func(lo, hi uint64, dd int64) *rapid.Generator[uint32] {
		return rapid.Custom(func(t *rapid.T) uint32 {
			k := rapid.Uint64Range(lo, hi).Draw(t, "k")
			d := rapid.Int64Range(-dd, dd).Draw(t, "d")
			return clampU32(int64(k*k) + d)
		})
	}
	return rapid.OneOf(edgyU32(), edgyU32(), square(0, 65535, 1), square(0, 65535, 1), square(65000, 65535, 2))
}

func propIsqrt(t *rapid.T, s SUT) error {
	n := isqrtInput().Draw(t, "n")
	r32, err := call(func() uint32 { return s.Isqrt(n) })
	if err != nil {
		return err
	}
	r, n64 := uint64(r32), uint64(n)
	if r*r > n64 {
		return fmt.Errorf("Isqrt(%d) = %d: r*r > n", n, r)
	}
	if (r+1)*(r+1) <= n64 {
		return fmt.Errorf("Isqrt(%d) = %d: (r+1)^2 <= n, not the largest", n, r)
	}
	return nil
}

// ---- LowerBound ----

func propLowerBound(t *rapid.T, s SUT) error {
	elem := rapid.OneOf(
		rapid.Uint32Range(0, 7), rapid.Uint32Range(0, 7), rapid.Uint32Range(0, 7),
		rapid.Uint32Range(0, 999), edgyU32(),
	)
	a := rapid.SliceOfN(elem, 0, 80).Draw(t, "a")
	slices.Sort(a)
	choices := []*rapid.Generator[uint32]{edgyU32(), rapid.Uint32Range(0, 8)}
	if len(a) > 0 {
		near := rapid.Custom(func(t *rapid.T) uint32 {
			i := rapid.IntRange(0, len(a)-1).Draw(t, "i")
			d := rapid.Int64Range(-1, 1).Draw(t, "d")
			return clampU32(int64(a[i]) + d)
		})
		choices = append(choices, near, near)
	}
	x := rapid.OneOf(choices...).Draw(t, "x")
	in := slices.Clone(a)
	i, err := call(func() int { return s.LowerBound(in, x) })
	if err != nil {
		return err
	}
	want := len(a)
	for k, e := range a {
		if e >= x {
			want = k
			break
		}
	}
	if i != want {
		return fmt.Errorf("LowerBound(%v, %d) = %d, expected first index with a[i] >= x: %d", a, x, i, want)
	}
	return nil
}

// ---- IntervalSet ----

type op struct{ a, b uint32 }

func point() *rapid.Generator[uint32] {
	small := rapid.Uint32Range(0, 39)
	return rapid.OneOf(small, small, small, small, small,
		rapid.Uint32Range(maxU32-40, maxU32), rapid.Uint32Range(maxU32-40, maxU32),
		rapid.Uint32Range(1000, 1039), edgyU32())
}

// rangeOp draws [a, b) with a < b: Go's InsertRange requires a non-empty range.
func rangeOp() *rapid.Generator[op] {
	nonEmpty := func(a, b uint32) op {
		if a > b {
			a, b = b, a
		}
		if a == b {
			if b < maxU32 {
				b++
			} else {
				a--
			}
		}
		return op{a, b}
	}
	ordered := rapid.Custom(func(t *rapid.T) op {
		return nonEmpty(point().Draw(t, "a"), point().Draw(t, "b"))
	})
	short := rapid.Custom(func(t *rapid.T) op {
		a := point().Draw(t, "a")
		l := rapid.Uint32Range(1, 4).Draw(t, "len")
		b := a + l
		if b < a {
			b = maxU32
		}
		return nonEmpty(a, b)
	})
	return rapid.OneOf(ordered, ordered, short)
}

type span struct{ lo, hi uint64 }

// modelRanges is the canonical list of ranges of {x : member(x)}, where
// membership can only change at an endpoint of ops.
func modelRanges(ops []op, member func(uint64) bool) []span {
	var pts []uint64
	for _, o := range ops {
		pts = append(pts, uint64(o.a), uint64(o.b))
	}
	slices.Sort(pts)
	pts = slices.Compact(pts)
	var out []span
	for i := 0; i+1 < len(pts); i++ {
		p, q := pts[i], pts[i+1]
		if member(p) {
			if n := len(out); n > 0 && out[n-1].hi == p {
				out[n-1].hi = q
			} else {
				out = append(out, span{p, q})
			}
		}
	}
	return out
}

func propIntervalSet(t *rapid.T, s SUT) error {
	ops := rapid.SliceOfN(rangeOp(), 0, 25).Draw(t, "ops")
	extra := rapid.SliceOfN(point(), 0, 5).Draw(t, "extra")
	var rs []intervalset.Range
	for n, o := range ops {
		prev := rs
		got, err := call(func() []intervalset.Range { return s.InsertRange(prev, o.a, o.b) })
		if err != nil {
			return err
		}
		rs = got
		done := ops[:n+1]
		member := func(x uint64) bool {
			for _, o := range done {
				if uint64(o.a) <= x && x < uint64(o.b) {
					return true
				}
			}
			return false
		}
		for k, r := range rs {
			if r.Lo >= r.Hi {
				return fmt.Errorf("after InsertRange(%d, %d): empty range %v at %d in %v", o.a, o.b, r, k, rs)
			}
			if k+1 < len(rs) && r.Hi >= rs[k+1].Lo {
				return fmt.Errorf("after InsertRange(%d, %d): ranges %d and %d overlap or touch: %v", o.a, o.b, k, k+1, rs)
			}
		}
		want := modelRanges(done, member)
		gotSpans := make([]span, len(rs))
		for k, r := range rs {
			gotSpans[k] = span{uint64(r.Lo), uint64(r.Hi)}
		}
		if !slices.Equal(gotSpans, want) {
			return fmt.Errorf("after inserts %v: ranges %v, expected %v", done, gotSpans, want)
		}
		probe := []uint32{0, 1, maxU32 - 1, maxU32}
		probe = append(probe, extra...)
		for _, d := range done {
			for _, p := range []uint32{d.a, d.b} {
				probe = append(probe, p, p-1, p+1)
			}
		}
		cur := rs
		for _, x := range probe {
			c, err := call(func() bool { return s.Contains(cur, x) })
			if err != nil {
				return err
			}
			if c != member(uint64(x)) {
				return fmt.Errorf("after inserts %v: Contains(%d) = %v", done, x, c)
			}
		}
	}
	return nil
}

// BlindChecks lists your checks.
func BlindChecks() []Check {
	return []Check{
		{Function: "Isqrt", Generator: "blind", prop: propIsqrt},
		{Function: "LowerBound", Generator: "blind", prop: propLowerBound},
		{Function: "IntervalSet", Generator: "blind", prop: propIntervalSet},
	}
}
