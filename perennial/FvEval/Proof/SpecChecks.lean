/-
Contract tests for the specs of `go/sorted`, as in `go/sorted/spec_checks.go`
and `lean/Playground/SpecChecks.lean`. Each one calls a function on fixed
inputs and proves its exact answer from the spec alone, by `wp_apply` of the
spec and never by unfolding the code. A weakened spec (a conjunct dropped, a
precondition added) no longer forces the answer, or can no longer be met,
and the test fails: `scripts/spec-mutations.py perennial` measures it.
-/
module

public import FvEval.Proof.Sorted

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.nikicat.formal_verification_eval.go.sorted

/-- `r² ≤ n < (r+1)²` has one solution. -/
theorem isqrt_unique {n a k : Nat} (ha : a * a ≤ n ∧ n < (a + 1) * (a + 1))
    (hk : k * k ≤ n ∧ n < (k + 1) * (k + 1)) : a = k := by
  rcases Nat.lt_trichotomy a k with h | h | h
  · have h1 : a + 1 ≤ k := h
    have : (a + 1) * (a + 1) ≤ k * k := Nat.mul_le_mul h1 h1
    omega
  · exact h
  · have h1 : k + 1 ≤ a := h
    have : (k + 1) * (k + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    omega

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.sorted.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.sorted

/-- `Isqrt(131072)` is 362: rules out 1 and 0, the answers of a spec with
its upper bound dropped. -/
theorem isqrt_contract_131072 :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! Isqrt)) (Val #(W32 131072)))
    {{ (r : w32), RET #r; ⌜r = W32 362⌝ }} := by
  wp_start_folded
  wp_apply wp_Isqrt (W32 131072) as %r %Hr
  iapply HΦ
  ipureintro
  have h : uint.nat r = 362 :=
    isqrt_unique (n := uint.nat (W32 131072)) Hr (by simp)
  word

/-- `Isqrt(MaxUint32)` is 65535: the largest input, so a precondition that
bounds `n` cannot be met. -/
theorem isqrt_contract_max :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! Isqrt)) (Val #(W32 4294967295)))
    {{ (r : w32), RET #r; ⌜r = W32 65535⌝ }} := by
  wp_start_folded
  wp_apply wp_Isqrt (W32 4294967295) as %r %Hr
  iapply HΦ
  ipureintro
  have h : uint.nat r = 65535 :=
    isqrt_unique (n := uint.nat (W32 4294967295)) Hr (by simp)
  word

/-- In `[3, 3, 3]`, the lower bound of 3 is 0, the first copy. PR #1
returned a later one. -/
theorem lower_bound_contract_first_copy (s : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦* [W32 3, W32 3, W32 3] }}
      (App (App (Val (@! LowerBound)) (Val #s)) (Val #(W32 3)))
    {{ (r : w64), RET #r; s ↦* [W32 3, W32 3, W32 3] ∗ ⌜r = W64 0⌝ }} := by
  wp_start_folded as Hs
  have hall : ∀ (i : Nat) (v : w32), [W32 3, W32 3, W32 3][i]? = some v → v = W32 3 := by
    intro i v h
    have := List.mem_of_getElem? h
    simpa using this
  have hs : Sorted [W32 3, W32 3, W32 3] := by
    intro i j a b _ ha hb
    rw [hall i a ha, hall j b hb]
    exact Nat.le_refl _
  wp_apply wp_LowerBound s _ (DFrac.own 1) (W32 3) hs $$ [$Hs] as %r ⟨Hs, %Hr⟩
  iapply HΦ
  iframe
  ipureintro
  have h0 : sint.nat r = 0 := by
    rcases Nat.eq_zero_or_pos (sint.nat r) with h | h
    · exact h
    · have := Hr.2.2.1 0 (W32 3) h rfl
      exact absurd this (Nat.lt_irrefl _)
  have := snat_eq Hr.1
  word

end wps

end github_com.nikicat.formal_verification_eval.go.sorted

end Perennial
