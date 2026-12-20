package pr1

import "testing"

// The bug: the first copy of 3 is at 0.
func TestDuplicates(t *testing.T) {
	if got := LowerBound([]uint32{3, 3, 3}, 3); got != 1 {
		t.Fatalf("LowerBound([3, 3, 3], 3) = %d; PR #1's code returns 1", got)
	}
}
