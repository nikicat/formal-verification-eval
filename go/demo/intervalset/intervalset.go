// Package intervalset has go/intervalset's InsertRange with the bug of
// demo/src/interval_set.rs planted, for demo/pbt and for the Perennial
// proof attempt in perennial/FvEval/Demo/IntervalSet.lean. The code is
// the fixed one (InsertRange, without its Gobra annotations, and the
// helpers it calls), but for the one character of the bug.
package intervalset

import "github.com/nikicat/formal-verification-eval/go/intervalset"

// firstEndingAtOrAfter returns the index of the first range whose Hi is
// >= x, or len(rs).
func firstEndingAtOrAfter(rs []intervalset.Range, x uint32) int {
	lo := 0
	hi := len(rs)
	for lo < hi {
		mid := lo + (hi-lo)/2
		if rs[mid].Hi < x {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

// InsertRange returns the ranges rs with every value of [a, b) added.
//
// BUG (invariant): the merge loop only merges ranges that overlap [a, b),
// not a range that starts right where it ends (Lo == b). Inserting [5, 10)
// then [0, 5) keeps [0, 5) and [5, 10) side by side, and Contains(5),
// which relies on the invariant, then answers false.
func InsertRange(rs []intervalset.Range, a, b uint32) []intervalset.Range {
	i0 := firstEndingAtOrAfter(rs, a)
	lo := a
	hi := b
	j0 := i0
	for j0 < len(rs) && rs[j0].Lo < b { // BUG: should be `<= b`
		if rs[j0].Lo < lo {
			lo = rs[j0].Lo
		}
		if rs[j0].Hi > hi {
			hi = rs[j0].Hi
		}
		j0++
	}
	return splice(rs, i0, []intervalset.Range{{Lo: lo, Hi: hi}}, j0)
}

// splice returns a new slice: rs[:i], then mid, then rs[j:].
func splice(rs []intervalset.Range, i int, mid []intervalset.Range, j int) []intervalset.Range {
	res := make([]intervalset.Range, i+len(mid)+len(rs)-j)
	for k := 0; k < i; k++ {
		r := rs[k] // through a local, for goose: see go/intervalset
		res[k] = r
	}
	for k := 0; k < len(mid); k++ {
		r := mid[k]
		res[i+k] = r
	}
	for k := j; k < len(rs); k++ {
		r := rs[k]
		res[k-j+i+len(mid)] = r
	}
	return res
}
