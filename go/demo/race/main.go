// Command race runs demo.SortedSet.InsertRacy from many goroutines until
// the set comes out unsorted: the race Gobra reports at its second Unlock.
// There is no data race (every access holds the lock), so `go test -race`
// stays silent; the bug is in the logic.
package main

import (
	"fmt"
	"slices"
	"sync"

	"github.com/nikicat/formal-verification-eval/go/demo"
)

func main() {
	for round := 1; round <= 10000; round++ {
		s := demo.NewSortedSet()
		var wg sync.WaitGroup
		for g := range uint32(8) {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for i := range uint32(50) {
					s.InsertRacy((i*8 + g) * 7919 % 1000)
				}
			}()
		}
		wg.Wait()
		if v := s.Contents(); !slices.IsSorted(v) {
			i := 0
			for v[i] <= v[i+1] {
				i++
			}
			fmt.Printf("round %d: unsorted at index %d: %d > %d (len %d)\n", round, i, v[i], v[i+1], len(v))
			return
		}
	}
	fmt.Println("no race observed in 10000 rounds")
}
