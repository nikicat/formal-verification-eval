---
status: todo
tags: [example, lean, verus, pbt]
---
# Example: number-theoretic transform (a deep mathematical spec)

## Goal
An NTT over the primes of the Barrett/Montgomery examples, with the spec
"multiplies polynomials mod xⁿ+1". Shows what a math library is worth:
Lean has Mathlib's ZMod, roots of unity and polynomials; Verus starts from
nothing and nonlinear arithmetic. PBT against the naive O(n²) product is
cheap and strong. Record proof size and effort per tool, and what PBT
finds of a planted bug.
