---
status: doing
tags: [go, example]
---
# Go: Goose and Perennial on the code Gobra could not verify

## Goal
Gobra v26.09 verified only the small functions, with workarounds, and
could not verify `go/intervalset/` (a slice of structs with invariants),
so rapid is the only working check of `IntervalSet` in Go. Try
[Goose](https://github.com/goose-lang/goose), which translates Go into
Rocq, with [Perennial](https://github.com/mit-pdos/perennial) (Iris
separation logic) for the proofs: first `go/sorted` (`Isqrt`,
`LowerBound`, `InsertSorted`, and `SortedSet` behind its `sync.Mutex`),
then `go/intervalset`, with the same specs and the planted bugs of
`go/demo`. Record what Goose's subset of Go accepts as written, the proof
size and effort next to Gobra's and Lean's, the setup cost (Rocq, Iris,
build times), and what is trusted (the translation, Goose's model of Go
and of `sync`). Fills the Go column of REPORT.md's tables with a second
verifier.

## Next
Pin Goose and Perennial versions that build together, and a Rocq
version, in a container image as for Gobra.
