package sorted

import (
	"slices"
	"sync"
	"testing"
)

func TestIsqrt(t *testing.T) {
	for _, c := range []struct{ n, want uint32 }{
		{0, 0}, {1, 1}, {3, 1}, {4, 2}, {15, 3}, {16, 4}, {17, 4},
		{131072, 362}, {1 << 31, 46340}, {4294967295, 65535},
	} {
		if got := Isqrt(c.n); got != c.want {
			t.Errorf("Isqrt(%d) = %d, want %d", c.n, got, c.want)
		}
	}
}

func TestLowerBound(t *testing.T) {
	a := []uint32{1, 3, 3, 3, 5, 9}
	for _, c := range []struct {
		x    uint32
		want int
	}{{0, 0}, {1, 0}, {2, 1}, {3, 1}, {4, 4}, {9, 5}, {10, 6}} {
		if got := LowerBound(a, c.x); got != c.want {
			t.Errorf("LowerBound(%v, %d) = %d, want %d", a, c.x, got, c.want)
		}
	}
	if got := LowerBound(nil, 1); got != 0 {
		t.Errorf("LowerBound(nil, 1) = %d, want 0", got)
	}
}

func TestInsertSorted(t *testing.T) {
	var v []uint32
	for _, x := range []uint32{5, 1, 4, 1, 9, 0, 9} {
		v = InsertSorted(v, x)
	}
	if want := []uint32{0, 1, 1, 4, 5, 9, 9}; !slices.Equal(v, want) {
		t.Errorf("got %v, want %v", v, want)
	}
}

// Run with -race: goroutines insert concurrently.
func TestSortedSetConcurrent(t *testing.T) {
	s := NewSortedSet()
	var wg sync.WaitGroup
	for g := range uint32(8) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range uint32(100) {
				s.Insert((i*8 + g) * 7919 % 1000)
			}
		}()
	}
	wg.Wait()
	got := s.Snapshot()
	if len(got) != 800 || !slices.IsSorted(got) {
		t.Errorf("len %d, sorted %v", len(got), slices.IsSorted(got))
	}
}

// The spec tests of spec_checks.go are verified by Gobra; run them too.
func TestSpecChecks(t *testing.T) {
	if r := specTestIsqrt(); r != 362 {
		t.Errorf("specTestIsqrt() = %d", r)
	}
	if r1, r2 := specTestLowerBound(); r1 != 0 || r2 != 3 {
		t.Errorf("specTestLowerBound() = %d, %d", r1, r2)
	}
}
