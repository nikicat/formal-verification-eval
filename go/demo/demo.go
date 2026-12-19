// Package demo has the pre-verification code of demo/src/lib.rs in Go,
// under the specs of go/sorted, plus a racy insert. EXPECTED TO FAIL:
// `make gobra-demo` shows one error per bug.
//
// The empty-slice bug looks different in Go: `len(a) - 1` is -1 (len is a
// signed int), not an underflow panic, and the loop happens to return 0.
// Gobra still rejects it: the invariant lo <= hi does not hold at entry.
package demo

import (
	"sync"

	"github.com/nikicat/formal-verification-eval/go/sorted"
)

// Isqrt, as first written.
//
// @ requires 0 <= n
// @ ensures integer(r) * integer(r) <= integer(n)
// @ ensures integer(n) < (integer(r) + 1) * (integer(r) + 1)
// @ decreases
func Isqrt(n uint32) (r uint32) {
	lo := uint32(0)
	hi := n
	// @ sorted.LemmaSquareSucc(integer(n))
	// @ invariant 0 <= lo && lo <= hi && hi <= n
	// @ invariant integer(lo) * integer(lo) <= integer(n)
	// @ invariant integer(n) < (integer(hi) + 1) * (integer(hi) + 1)
	// @ decreases hi - lo
	for lo < hi {
		mid := lo + (hi-lo+1)/2 // ✗ `+ 1` overflows for n == MaxUint32
		if mid*mid <= n {       // ✗ overflows once mid > 65535
			lo = mid
		} else {
			hi = mid - 1
		}
	}
	return lo
}

// LowerBound, as first written.
//
// @ preserves acc(a, 1/4)
// @ requires len(a) <= 9223372036854775807
// @ requires forall i, j int :: { a[i], a[j] } 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]
// @ ensures 0 <= r && r <= len(a)
// @ ensures forall i int :: { a[i] } 0 <= i && i < r ==> a[i] < x
// @ ensures forall i int :: { a[i] } r <= i && i < len(a) ==> x <= a[i]
// @ decreases
func LowerBound(a []uint32, x uint32) (r int) {
	lo := 0
	hi := len(a) - 1 // ✗ claims a[len(a)-1] >= x, which nothing guarantees
	// @ invariant acc(a, 1/4)
	// @ invariant forall i, j int :: { a[i], a[j] } 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]
	// @ invariant 0 <= lo && lo <= hi && hi <= len(a)
	// @ invariant forall i int :: { a[i] } 0 <= i && i < lo ==> a[i] < x
	// @ invariant forall i int :: { a[i] } hi <= i && i < len(a) ==> x <= a[i]
	// @ decreases hi - lo
	for lo < hi {
		mid := lo + (hi-lo)/2
		if a[mid] < x {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

// SortedSet is go/sorted's SortedSet, with the same lock invariant.
type SortedSet struct {
	mu   sync.Mutex
	data []uint32
}

/*@
pred sortedInv(s *SortedSet) {
	acc(&s.data) && acc(s.data) && len(s.data) <= sorted.MaxLen &&
	forall i, j int :: { s.data[i], s.data[j] } 0 <= i && i <= j && j < len(s.data) ==> s.data[i] <= s.data[j]
}
@*/

// InsertRacy is an "optimization" of sorted.SortedSet.Insert: keep the
// critical sections short by searching under the lock, releasing it, and
// taking it again only to insert. (Real code would search under
// RWMutex.RLock; Gobra has no RWMutex model, and the bug is the same.)
//
// @ requires acc(s.mu.LockP(), _) && s.mu.LockInv() == sortedInv{s}
func (s *SortedSet) InsertRacy(x uint32) {
	s.mu.Lock()
	// @ unfold sortedInv{s}()
	pos := sorted.LowerBound(s.data, x)
	// @ fold sortedInv{s}()
	s.mu.Unlock()
	// ✗ another goroutine can insert here: pos may no longer be the right place
	s.mu.Lock()
	// @ unfold sortedInv{s}()
	if pos <= len(s.data) && len(s.data) < sorted.MaxLen {
		s.data = sorted.InsertAt(s.data, pos, x)
	}
	// @ fold sortedInv{s}()
	s.mu.Unlock()
}

// NewSortedSet returns an empty set, ready to share between goroutines.
//
// @ ensures acc(s.mu.LockP(), _) && s.mu.LockInv() == sortedInv{s}
// @ decreases
func NewSortedSet() (s *SortedSet) {
	s = &SortedSet{}
	// @ fold sortedInv{s}()
	// @ s.mu.SetInv(sortedInv{s})
	return s
}

// Contents returns the set's slice, for demo/race. Not verified.
//
// @ trusted
func (s *SortedSet) Contents() []uint32 {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.data
}
