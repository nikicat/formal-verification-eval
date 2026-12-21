// Package pbt states the specs of go/sorted and go/intervalset as rapid
// properties, for comparing property-based testing with the proofs; it is
// the Go counterpart of pbt/properties.rs. pbt_test.go checks them against
// the fixed code, where every property must hold; demo/pbt against the
// planted bugs of go/demo, with rapid and with Go's coverage-guided fuzzer.
//
// Each property comes with two generators: plain, rapid's default for the
// input types, as one writes it without knowing where bugs hide; and
// informed, chosen knowing the domain (small key ranges so that ranges
// touch, edge values).
package pbt

import (
	"errors"
	"fmt"
	"regexp"
	"slices"
	"time"

	"github.com/nikicat/formal-verification-eval/go/intervalset"
	"pgregory.net/rapid"
)

// SUT is the code under test: the fixed packages or go/demo's.
type SUT struct {
	Isqrt       func(n uint32) uint32
	LowerBound  func(a []uint32, x uint32) int
	InsertRange func(rs []intervalset.Range, a, b uint32) []intervalset.Range
	Contains    func(rs []intervalset.Range, x uint32) bool
}

// A property returns nil when it holds, and why not otherwise.
type property func(t *rapid.T, s SUT) error

// timeout bounds every call into the code under test. go/demo's Isqrt
// loops forever at MaxUint32, where Rust's overflow check would panic;
// the call is then left spinning in its goroutine, and reported as
// ErrLoops.
const timeout = 100 * time.Millisecond

// A panic is a failure too; it is caught here, since it happens in the
// call's own goroutine.
// ErrLoops is a call that did not return within timeout.
var ErrLoops = fmt.Errorf("no answer within %v: loops forever", timeout)

func call[R any](f func() R) (R, error) {
	type result struct {
		r   R
		err error
	}
	done := make(chan result, 1)
	go func() {
		defer func() {
			if p := recover(); p != nil {
				done <- result{err: fmt.Errorf("panic: %v", p)}
			}
		}()
		done <- result{r: f()}
	}()
	select {
	case res := <-done:
		return res.r, res.err
	case <-time.After(timeout):
		var zero R
		return zero, ErrLoops
	}
}

// ---- Isqrt: the largest r with r·r ≤ n ----

func isqrtProp(gen *rapid.Generator[uint32]) property {
	return func(t *rapid.T, s SUT) error {
		n := gen.Draw(t, "n")
		r, err := call(func() uint32 { return s.Isqrt(n) })
		if err != nil {
			return fmt.Errorf("Isqrt(%d): %w", n, err)
		}
		if r64, n64 := uint64(r), uint64(n); r64*r64 > n64 || (r64+1)*(r64+1) <= n64 {
			return fmt.Errorf("Isqrt(%d) = %d", n, r)
		}
		return nil
	}
}

// ---- LowerBound: the first index whose element is ≥ x ----

func lowerBoundProp(elem, xs *rapid.Generator[uint32], maxLen int) property {
	return func(t *rapid.T, s SUT) error {
		a := rapid.SliceOfN(elem, 0, maxLen).Draw(t, "a")
		slices.Sort(a)
		x := xs.Draw(t, "x")
		r, err := call(func() int { return s.LowerBound(a, x) })
		if err != nil {
			return fmt.Errorf("LowerBound: %w", err)
		}
		if r < 0 || r > len(a) {
			return fmt.Errorf("LowerBound = %d, out of [0, len]", r)
		}
		for i, y := range a {
			if (i < r) != (y < x) {
				return fmt.Errorf("LowerBound = %d, element %d is on the wrong side", r, i)
			}
		}
		return nil
	}
}

// ---- IntervalSet: InsertRange adds [a, b); the ranges stay non-empty,
// sorted, and neither overlap nor touch ----

func intervalSetProp(bound *rapid.Generator[uint32]) property {
	return func(t *rapid.T, s SUT) error {
		ops := rapid.SliceOfN(rapid.Custom(func(t *rapid.T) [2]uint32 {
			return [2]uint32{bound.Draw(t, "a"), bound.Draw(t, "b")}
		}), 0, 10).Draw(t, "ops")
		var rs []intervalset.Range
		var model [][2]uint32
		probes := map[uint32]bool{}
		for _, op := range ops {
			a, b := op[0], op[1]
			if a >= b { // InsertRange requires a < b
				continue
			}
			var err error
			if rs, err = call(func() []intervalset.Range { return s.InsertRange(rs, a, b) }); err != nil {
				return fmt.Errorf("InsertRange(%d, %d): %w", a, b, err)
			}
			model = append(model, op)
			for _, p := range []uint32{a, b} {
				probes[p] = true
				probes[p-min(p, 1)] = true
				probes[p+min(^p, 1)] = true
			}
			for i, g := range rs {
				if g.Lo >= g.Hi {
					return fmt.Errorf("empty range %d", i)
				}
				if i+1 < len(rs) && g.Hi >= rs[i+1].Lo {
					return fmt.Errorf("ranges %d and %d overlap or touch", i, i+1)
				}
			}
			for x := range probes {
				want := slices.ContainsFunc(model, func(m [2]uint32) bool { return m[0] <= x && x < m[1] })
				if s.Contains(rs, x) != want {
					return fmt.Errorf("Contains(%d) = %v", x, !want)
				}
			}
		}
		return nil
	}
}

// ---- Running them ----

// Check is one property with one generator.
type Check struct {
	Function, Generator string
	prop                property
}

// Checks lists every property, each with its plain and its informed
// generator, then the blind checks of blind.go.
func Checks() []Check {
	edges := rapid.SampledFrom([]uint32{0, 1, 1<<32 - 2, 1<<32 - 1})
	return append([]Check{
		{"Isqrt", "plain", isqrtProp(rapid.Uint32())},
		{"Isqrt", "informed", isqrtProp(rapid.OneOf(edges, rapid.Uint32()))},
		{"LowerBound", "plain", lowerBoundProp(rapid.Uint32(), rapid.Uint32(), 20)},
		{"LowerBound", "informed", lowerBoundProp(rapid.Uint32Range(0, 9), rapid.Uint32Range(0, 11), 8)},
		{"IntervalSet", "plain", intervalSetProp(rapid.Uint32())},
		{"IntervalSet", "informed", intervalSetProp(rapid.Uint32Range(0, 31))},
	}, BlindChecks()...)
}

func (c Check) String() string { return c.Function + "/" + c.Generator }

// Run records what happened to one check: the number of cases up to the
// first failure, and every distinct failure seen, shrinking included, with
// digits removed: two bugs in one function show up as two kinds, though
// shrinking reports only one.
type Run struct {
	calls        int
	FirstFailure int
	Kinds        map[string]bool
	// OnLoop, if set, is called with the failure when a call loops
	// forever, before rapid sees it. Every such call keeps a core busy
	// until the process exits, and shrinking makes many: a driver can stop
	// there.
	OnLoop func(error)
}

var digits = regexp.MustCompile(`[0-9]+`)

// Prop is the check's property against s, as rapid runs it, recording into
// run.
func (c Check) Prop(s SUT, run *Run) func(*rapid.T) {
	return func(t *rapid.T) {
		run.calls++
		if err := c.prop(t, s); err != nil {
			if run.FirstFailure == 0 {
				run.FirstFailure = run.calls
			}
			if run.Kinds == nil {
				run.Kinds = map[string]bool{}
			}
			run.Kinds[digits.ReplaceAllString(err.Error(), "")] = true
			if errors.Is(err, ErrLoops) && run.OnLoop != nil {
				run.OnLoop(err)
			}
			t.Fatal(err)
		}
	}
}
