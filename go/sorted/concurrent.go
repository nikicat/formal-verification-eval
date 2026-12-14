package sorted

import "sync"

// SortedSet is a sorted slice shared between goroutines behind a mutex. Its
// lock invariant, sortedInv, says the slice is sorted: Gobra checks it at
// every Unlock and assumes it at every Lock, so whatever the interleaving
// of goroutines calling Insert and Snapshot, nobody sees an unsorted slice.
// This mirrors verus/concurrent.rs; Aeneas has no counterpart.
//
// Not proved: that every insert lands, or what the slice contains. That is
// a property of all the goroutines together and needs ghost state shared
// between them, beyond what a lock invariant says.
type SortedSet struct {
	mu   sync.Mutex
	data []uint32
}

/*@
pred sortedInv(s *SortedSet) {
	acc(&s.data) && acc(s.data) && len(s.data) <= MaxLen &&
	forall i, j int :: { s.data[i], s.data[j] } 0 <= i && i <= j && j < len(s.data) ==> s.data[i] <= s.data[j]
}
@*/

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

// Insert adds x, unless the set is full. It reports whether it did.
//
// @ requires acc(s.mu.LockP(), _) && s.mu.LockInv() == sortedInv{s}
func (s *SortedSet) Insert(x uint32) (inserted bool) {
	s.mu.Lock()
	// @ unfold sortedInv{s}()
	if len(s.data) < MaxLen {
		s.data = InsertSorted(s.data, x)
		inserted = true
	}
	// Gobra checks the lock invariant here: s.data must still be sorted.
	// @ fold sortedInv{s}()
	s.mu.Unlock()
	return inserted
}

// Snapshot returns a copy of the set's current contents.
//
// @ requires acc(s.mu.LockP(), _) && s.mu.LockInv() == sortedInv{s}
// @ ensures acc(res)
// @ ensures forall i, j int :: { res[i], res[j] } 0 <= i && i <= j && j < len(res) ==> res[i] <= res[j]
func (s *SortedSet) Snapshot() (res []uint32) {
	s.mu.Lock()
	// @ unfold sortedInv{s}()
	res = make([]uint32, len(s.data))
	// @ invariant acc(&s.data, 1/2) && acc(s.data, 1/2) && acc(res) && len(res) == len(s.data)
	// @ invariant 0 <= i && i <= len(res)
	// @ invariant forall k int :: { res[k] } 0 <= k && k < i ==> res[k] == s.data[k]
	// @ decreases len(res) - i
	for i := 0; i < len(res); i++ {
		res[i] = s.data[i]
	}
	// @ fold sortedInv{s}()
	s.mu.Unlock()
	return res
}
