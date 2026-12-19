package pbt

import (
	"flag"
	"testing"

	"github.com/nikicat/formal-verification-eval/go/intervalset"
	"github.com/nikicat/formal-verification-eval/go/sorted"
	"pgregory.net/rapid"
)

var fixed = SUT{sorted.Isqrt, sorted.LowerBound, intervalset.InsertRange, intervalset.Contains}

// As many cases as tests/pbt.rs runs; -rapid.checks overrides it.
func init() { flag.Set("rapid.checks", "2000") }

// Every property holds for the fixed code.
func TestProperties(t *testing.T) {
	for _, c := range Checks() {
		t.Run(c.String(), func(t *testing.T) {
			rapid.Check(t, c.Prop(fixed, &Run{}))
		})
	}
}
