// Package intervalset has src/interval_set.rs in Go, verified with Gobra.
//
// A set of uint32 values stored as half-open ranges [Lo, Hi). The
// invariant ("valid") is written out in each contract: every range is
// non-empty, and each ends before any later one starts.
package intervalset

// Range is the half-open range [Lo, Hi).
type Range struct {
	Lo, Hi uint32
}

/*@
// x is in [lo, hi). A pure function without quantifiers, so that it can
// serve as a trigger.
ghost
decreases
pure func Btw(lo, x, hi int) bool {
	return lo <= x && x < hi
}
@*/

// firstEndingAtOrAfter returns the index of the first range with Hi >= x,
// or len(rs).
//
// @ preserves acc(rs, 1/4)
// @ requires len(rs) <= maxInt
// @ requires forall k int :: { &rs[k] } 0 <= k && k < len(rs) ==> rs[k].Lo < rs[k].Hi
// @ requires forall k, m int :: { &rs[k], &rs[m] } 0 <= k && k < m && m < len(rs) ==> rs[k].Hi < rs[m].Lo
// @ ensures 0 <= r && r <= len(rs)
// @ ensures forall k int :: { &rs[k] } 0 <= k && k < r ==> rs[k].Hi < x
// @ ensures forall k int :: { &rs[k] } r <= k && k < len(rs) ==> x <= rs[k].Hi
// @ decreases
func firstEndingAtOrAfter(rs []Range, x uint32) (r int) {
	lo := 0
	hi := len(rs)
	//@ invariant acc(rs, 1/4)
	//@ invariant forall k int :: { &rs[k] } 0 <= k && k < len(rs) ==> rs[k].Lo < rs[k].Hi
	//@ invariant forall k, m int :: { &rs[k], &rs[m] } 0 <= k && k < m && m < len(rs) ==> rs[k].Hi < rs[m].Lo
	//@ invariant 0 <= lo && lo <= hi && hi <= len(rs)
	//@ invariant forall k int :: { &rs[k] } 0 <= k && k < lo ==> rs[k].Hi < x
	//@ invariant forall k int :: { &rs[k] } hi <= k && k < len(rs) ==> x <= rs[k].Hi
	//@ decreases hi - lo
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

// Contains reports whether x is in one of the ranges.
//
// @ preserves acc(rs, 1/4)
// @ requires len(rs) <= maxInt
// @ requires forall k int :: { &rs[k] } 0 <= k && k < len(rs) ==> rs[k].Lo < rs[k].Hi
// @ requires forall k, m int :: { &rs[k], &rs[m] } 0 <= k && k < m && m < len(rs) ==> rs[k].Hi < rs[m].Lo
// @ ensures res == exists k int :: { Btw(int(rs[k].Lo), int(x), int(rs[k].Hi)) } 0 <= k && k < len(rs) && Btw(int(rs[k].Lo), int(x), int(rs[k].Hi))
// @ decreases
func Contains(rs []Range, x uint32) (res bool) {
	i := firstEndingAtOrAfter(rs, x)
	if i < len(rs) {
		if rs[i].Lo <= x {
			if x < rs[i].Hi {
				//@ assert Btw(int(rs[i].Lo), int(x), int(rs[i].Hi))
				return true
			}
		}
		//@ assert !Btw(int(rs[i].Lo), int(x), int(rs[i].Hi))
	}
	return false
}

// InsertRange returns the ranges rs with every value of [a, b) added, as
// a new slice: rs[:i], then the merged range, then rs[j:]. The ghost
// results i and j say which ranges were merged.
//
// @ preserves acc(rs, 1/4)
// @ requires len(rs) < MaxLen
// @ requires a < b
// @ requires forall k int :: { &rs[k] } 0 <= k && k < len(rs) ==> rs[k].Lo < rs[k].Hi
// @ requires forall k, m int :: { &rs[k], &rs[m] } 0 <= k && k < m && m < len(rs) ==> rs[k].Hi < rs[m].Lo
// @ ensures acc(res)
// @ ensures 0 <= i && i <= j && j <= len(rs) && len(res) == i + 1 + len(rs) - j
// The result is valid.
// @ ensures forall k int :: { &res[k] } 0 <= k && k < len(res) ==> res[k].Lo < res[k].Hi
// @ ensures forall k, m int :: { &res[k], &res[m] } 0 <= k && k < m && m < len(res) ==> res[k].Hi < res[m].Lo
// It is rs[:i], the merged range res[i], then rs[j:].
// @ ensures forall k int :: { &rs[k] } 0 <= k && k < i ==> res[k] == rs[k]
// @ ensures forall k int :: { &rs[k] } j <= k && k < len(rs) ==> res[k-j+i+1] == rs[k]
// @ ensures forall k int :: { &res[k] } i < k && k < len(res) ==> res[k] == rs[k-i-1+j]
// Ranges before i end before a, ranges from j start after b, and the ones
// in between overlap or touch [a, b], and lie inside the merged range.
// @ ensures forall k int :: { &rs[k] } 0 <= k && k < i ==> rs[k].Hi < a
// @ ensures forall k int :: { &rs[k] } j <= k && k < len(rs) ==> b < rs[k].Lo
// @ ensures forall k int :: { &rs[k] } i <= k && k < j ==> a <= rs[k].Hi && rs[k].Lo <= b
// @ ensures forall k int :: { &rs[k] } i <= k && k < j ==> res[i].Lo <= rs[k].Lo && rs[k].Hi <= res[i].Hi
// The merged range is [a, b) stretched to the first and last of them.
// @ ensures res[i].Lo <= a && b <= res[i].Hi
// @ ensures res[i].Lo == a || (i < j && res[i].Lo == rs[i].Lo)
// @ ensures res[i].Hi == b || (i < j && res[i].Hi == rs[j-1].Hi)
// @ decreases
func InsertRange(rs []Range, a, b uint32) (res []Range /*@, ghost i int, ghost j int @*/) {
	i0 := firstEndingAtOrAfter(rs, a)
	lo := a
	hi := b
	j0 := i0
	//@ invariant acc(rs, 1/4)
	//@ invariant forall k int :: { &rs[k] } 0 <= k && k < len(rs) ==> rs[k].Lo < rs[k].Hi
	//@ invariant forall k, m int :: { &rs[k], &rs[m] } 0 <= k && k < m && m < len(rs) ==> rs[k].Hi < rs[m].Lo
	//@ invariant forall k int :: { &rs[k] } i0 <= k && k < len(rs) ==> a <= rs[k].Hi
	//@ invariant 0 <= i0 && i0 <= j0 && j0 <= len(rs)
	//@ invariant lo <= a && b <= hi
	//@ invariant forall k int :: { &rs[k] } i0 <= k && k < j0 ==> a <= rs[k].Hi && rs[k].Lo <= b
	//@ invariant forall k int :: { &rs[k] } i0 <= k && k < j0 ==> lo <= rs[k].Lo && rs[k].Hi <= hi
	//@ invariant lo == a || (i0 < j0 && lo == rs[i0].Lo)
	//@ invariant hi == b || (i0 < j0 && hi == rs[j0-1].Hi)
	//@ decreases len(rs) - j0
	for j0 < len(rs) && rs[j0].Lo <= b {
		if rs[j0].Lo < lo {
			lo = rs[j0].Lo
		}
		if rs[j0].Hi > hi {
			hi = rs[j0].Hi
		}
		j0++
	}
	res = make([]Range, i0+1+len(rs)-j0)
	//@ invariant acc(rs, 1/4) && acc(res) && len(res) == i0 + 1 + len(rs) - j0
	//@ invariant 0 <= k && k <= i0 && i0 <= j0 && j0 <= len(rs)
	//@ invariant forall m int :: { &rs[m] } 0 <= m && m < k ==> res[m] == rs[m]
	//@ decreases i0 - k
	for k := 0; k < i0; k++ {
		// Through a local: goose refuses a struct copy from one memory
		// place to another, which its semantics copies by value but the Go
		// compiler does not when the two partly overlap.
		r := rs[k]
		res[k] = r
	}
	res[i0] = Range{lo, hi}
	//@ invariant acc(rs, 1/4) && acc(res) && len(res) == i0 + 1 + len(rs) - j0
	//@ invariant 0 <= i0 && i0 <= j0 && j0 <= k && k <= len(rs)
	//@ invariant forall m int :: { &rs[m] } 0 <= m && m < i0 ==> res[m] == rs[m]
	//@ invariant res[i0] == Range{lo, hi}
	//@ invariant forall m int :: { &rs[m] } j0 <= m && m < k ==> res[m-j0+i0+1] == rs[m]
	//@ decreases len(rs) - k
	for k := j0; k < len(rs); k++ {
		r := rs[k] // through a local, for goose: see the first copy loop
		res[k-j0+i0+1] = r
	}
	//@ assert forall m int :: { &res[m] } i0 < m && m < len(res) ==> res[m] == rs[m-i0-1+j0]
	return res /*@, i0, j0 @*/
}

// MaxLen bounds the slices InsertRange accepts, so that len(rs)+1 cannot
// overflow.
const MaxLen = 1 << 40

const maxInt = 1<<63 - 1
