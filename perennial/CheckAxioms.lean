import FvEval

/-! Run by `make goose`. Every theorem must list only Lean's standard axioms
(propext, Classical.choice, Quot.sound): no `sorryAx`. -/

open Perennial github_com.nikicat.formal_verification_eval.go.sorted

#print axioms wp_Isqrt
#print axioms wp_LowerBound
#print axioms wp_InsertAt
#print axioms wp_InsertSorted
#print axioms wp_NewSortedSet
#print axioms wp_SortedSet_Insert
#print axioms wp_SortedSet_Snapshot
#print axioms isqrt_contract_131072
#print axioms isqrt_contract_max
#print axioms lower_bound_contract_first_copy

open github_com.nikicat.formal_verification_eval.go.intervalset in
#print axioms wp_firstEndingAtOrAfter
open github_com.nikicat.formal_verification_eval.go.intervalset in
#print axioms wp_Contains
open github_com.nikicat.formal_verification_eval.go.intervalset in
#print axioms wp_InsertRange
open github_com.nikicat.formal_verification_eval.go.intervalset in
#print axioms wp_splice
open github_com.nikicat.formal_verification_eval.go.intervalset in
#print axioms wp_firstStartingFrom
open github_com.nikicat.formal_verification_eval.go.intervalset in
#print axioms wp_trim
open github_com.nikicat.formal_verification_eval.go.intervalset in
#print axioms wp_RemoveRange

open github_com.nikicat.formal_verification_eval.go.arith in
#print axioms wp_NewBarrett
open github_com.nikicat.formal_verification_eval.go.arith in
#print axioms wp_Barrett_Reduce
open github_com.nikicat.formal_verification_eval.go.arith in
#print axioms wp_NewMontgomery
open github_com.nikicat.formal_verification_eval.go.arith in
#print axioms wp_Montgomery_Reduce
