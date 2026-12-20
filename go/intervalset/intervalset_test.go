package intervalset

import (
	"math/rand"
	"testing"
)

// valid: every range non-empty, each ending before the next starts.
func valid(rs []Range) bool {
	for k, r := range rs {
		if r.Lo >= r.Hi || (k > 0 && rs[k-1].Hi >= r.Lo) {
			return false
		}
	}
	return true
}

// Random inserts and removes over [0, 40), checked against a bitmap after
// each one.
func TestAgainstBitmap(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for run := 0; run < 2000; run++ {
		var rs []Range
		var set [41]bool
		for op := 0; op < 12; op++ {
			a := uint32(rng.Intn(40))
			b := a + 1 + uint32(rng.Intn(40-int(a)))
			insert := rng.Intn(2) == 0
			if insert {
				rs = InsertRange(rs, a, b)
			} else {
				rs = RemoveRange(rs, a, b)
			}
			for y := a; y < b; y++ {
				set[y] = insert
			}
			if !valid(rs) {
				t.Fatalf("run %d: not valid after %v [%d, %d): %v", run, insert, a, b, rs)
			}
			for y := uint32(0); y <= 40; y++ {
				if Contains(rs, y) != set[y] {
					t.Fatalf("run %d: Contains(%d) = %v after %v [%d, %d): %v", run, y, !set[y], insert, a, b, rs)
				}
			}
		}
	}
}

func TestRemove(t *testing.T) {
	rs := InsertRange(nil, 10, 20)
	rs = InsertRange(rs, 30, 40)
	rs = RemoveRange(rs, 12, 15) // splits [10, 20)
	rs = RemoveRange(rs, 18, 35) // cuts across two ranges
	rs = RemoveRange(rs, 12, 15) // already gone
	rs = RemoveRange(rs, 40, 50) // touches on the left only
	rs = RemoveRange(rs, 0, 10)  // touches on the right only
	want := []Range{{10, 12}, {15, 18}, {35, 40}}
	if len(rs) != len(want) {
		t.Fatalf("got %v, want %v", rs, want)
	}
	for k := range want {
		if rs[k] != want[k] {
			t.Fatalf("got %v, want %v", rs, want)
		}
	}
}
