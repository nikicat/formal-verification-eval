// Package intervalset has go/intervalset's InsertRange with the bug of
// demo/src/interval_set.rs planted, for demo/pbt. Not verified: Gobra
// could not verify even the fixed one (see EVALUATION.md).
package intervalset

import "github.com/nikicat/formal-verification-eval/go/intervalset"

// InsertRange returns the ranges rs with every value of [a, b) added.
//
// BUG (invariant): the merge loop only merges ranges that overlap [a, b),
// not a range that starts right where it ends (Lo == b). Inserting [5, 10)
// then [0, 5) keeps [0, 5) and [5, 10) side by side, and Contains(5),
// which relies on the invariant, then answers false.
func InsertRange(rs []intervalset.Range, a, b uint32) []intervalset.Range {
	i := 0 // the first range with Hi >= a
	for i < len(rs) && rs[i].Hi < a {
		i++
	}
	lo, hi, j := a, b, i
	for j < len(rs) && rs[j].Lo < b { // BUG: should be `<= b`
		lo = min(lo, rs[j].Lo)
		hi = max(hi, rs[j].Hi)
		j++
	}
	res := append([]intervalset.Range{}, rs[:i]...)
	res = append(res, intervalset.Range{Lo: lo, Hi: hi})
	return append(res, rs[j:]...)
}
