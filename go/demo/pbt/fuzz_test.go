package main

import (
	"testing"

	"pgregory.net/rapid"
)

// The checks of go/pbt as fuzz targets: rapid's generators read their
// choices from the bytes Go's coverage-guided fuzzer mutates. main runs
// them with -test.fuzz; on its own, `go test` only tries the empty input.

func fuzz(f *testing.F, name string) {
	f.Fuzz(rapid.MakeFuzz(fuzzProp(name)))
}

func FuzzIsqrtPlain(f *testing.F)          { fuzz(f, "Isqrt/plain") }
func FuzzIsqrtInformed(f *testing.F)       { fuzz(f, "Isqrt/informed") }
func FuzzLowerBoundPlain(f *testing.F)     { fuzz(f, "LowerBound/plain") }
func FuzzLowerBoundInformed(f *testing.F)  { fuzz(f, "LowerBound/informed") }
func FuzzIntervalSetPlain(f *testing.F)    { fuzz(f, "IntervalSet/plain") }
func FuzzIntervalSetInformed(f *testing.F) { fuzz(f, "IntervalSet/informed") }
func FuzzIsqrtBlind(f *testing.F)          { fuzz(f, "Isqrt/blind") }
func FuzzLowerBoundBlind(f *testing.F)     { fuzz(f, "LowerBound/blind") }
func FuzzIntervalSetBlind(f *testing.F)    { fuzz(f, "IntervalSet/blind") }
