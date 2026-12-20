// Package pr1 has LowerBound as PR #1 changed it (commit 3845140, Rust):
// it returns as soon as a[mid] == x. Every test passed. For the Perennial
// proof attempt in perennial/FvEval/Demo/PR1.lean; not verified.
package pr1

// LowerBound should return the index of the first element >= x in the
// sorted slice a, or len(a).
//
// BUG (functional): on duplicates, the early return gives the copy of x
// the search happens to hit, not the first one: LowerBound([3, 3, 3], 3)
// is 1, not 0.
func LowerBound(a []uint32, x uint32) int {
	lo := 0
	hi := len(a)
	for lo < hi {
		mid := lo + (hi-lo)/2
		v := a[mid]
		if v == x {
			// Exact hit: nothing left to narrow down.
			return mid
		}
		if v < x {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}
