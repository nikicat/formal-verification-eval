/-
PR #1 (`go/demo/pr1`): `LowerBound` returns as soon as `a[mid] == x`, which
passed every test. Under the spec of `FvEval/Proof/Sorted.lean`, EXPECTED TO
FAIL at the early return: on duplicates, `mid` need not be the first copy.
The rest of the attempt is the fixed version's proof. `make goose-demo-check`
counts the errors.
-/
module
public import FvEval.GeneratedProof.github_com.nikicat.formal_verification_eval.go.demo.pr1
public import FvEval.Proof.Sorted

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
namespace github_com.nikicat.formal_verification_eval.go.demo.pr1

open github_com.nikicat.formal_verification_eval.go.sorted (Sorted IsLowerBound snat_eq Sorted.lt_upto Sorted.ge_from)

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.demo.pr1.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.demo.pr1

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

theorem wp_LowerBound (s : GoSlice) (vs : List w32) (dq : DFrac) (x : w32) (hs : Sorted vs) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} vs }}
      (App (App (Val (@! LowerBound)) (Val #s)) (Val #x))
    {{ (r : w64), RET #r; s ↦*{dq} vs ∗ ⌜0 ≤ sint.Z r ∧ IsLowerBound vs x (sint.nat r)⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave HI : (∃ lo hi : w64,
      "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z s.len ∧
        (∀ (i : Nat) (v : w32), i < sint.nat lo → vs[i]? = some v → uint.nat v < uint.nat x) ∧
        (∀ (i : Nat) (v : w32), sint.nat hi ≤ i → vs[i]? = some v → uint.nat x ≤ uint.nat v)⌝
      : IProp GF) $$ [lo hi]
  · iexists W64 0, s.len
    iframe
    ipureintro
    refine ⟨by word, by word, by word, ?_, ?_⟩
    · intro i v hi; simp only [show sint.nat (W64 0) = 0 by word] at hi; omega
    · intro i v hi hv
      have : vs.length ≤ i := by omega
      simp [List.getElem?_eq_none this] at hv
  wp_for HI
  wp_if_destruct
  · have hlt : sint.Z lo < sint.Z hi := Hif
    have hm : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) = sint.Z lo + (sint.Z hi - sint.Z lo) / 2 := by
      word
    have hb1 : 0 ≤ sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) := by omega
    have hb2 : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) < sint.Z s.len := by omega
    simp only [hb1, hb2, _root_.and_self, ↓reduceIte]
    list_elem vs (sint.nat (lo + BitVec.sdiv (hi - lo) (W64 2))) as v
    wp_apply wp_load_slice_index s (sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2))) vs _ v hb1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hv_lookup
    generalize hmdef : lo + BitVec.sdiv (hi - lo) (W64 2) = m at *
    have hmlo : sint.Z lo ≤ sint.Z m := by omega
    have hmhi : sint.Z m < sint.Z hi := by omega
    have hmn := snat_eq (x := m) (by omega)
    have hlen' := snat_eq (x := s.len) Hlen.2
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    wp_if_destruct
    · -- `v == x`: PR #1 returns `mid` at once
      have hvx := Hif
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      refine ⟨by omega, by omega, ?_, hs.ge_from Hv_lookup (by rw [hvx]; exact Nat.le_refl _)⟩
      -- everything before `mid` must be `< x`; the invariant knows it only before `lo`
      intro i u hi hu
      exact Hinv.2.2.2.1 i u (by omega) hu -- ✗
    · -- `v != x`
      have hvx := Hif
      wp_if_destruct
      · -- `v < x`: `lo = mid + 1`
        have hm1 : sint.Z (m + W64 1) = sint.Z m + 1 := by word
        have hm1n := snat_eq (x := m + W64 1) (by omega)
        wp_for_post
        iframe
        iexists m + W64 1, hi
        iframe
        ipureintro
        refine ⟨by omega, by omega, Hinv.2.2.1, ?_, Hinv.2.2.2.2⟩
        intro i u hi hu
        exact hs.lt_upto Hv_lookup (by word) i u (by omega) hu
      · -- `v > x`: `hi = mid`
        wp_for_post
        iframe
        iexists lo, m
        iframe
        ipureintro
        exact ⟨Hinv.1, hmlo, by omega, Hinv.2.2.2.1, hs.ge_from Hv_lookup (by word)⟩
  · -- the loop ends at `lo = hi`
    iapply HΦ
    iframe
    ipureintro
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    have hlen' := snat_eq (x := s.len) Hlen.2
    refine ⟨Hinv.1, by omega, Hinv.2.2.2.1, fun i u hi hu => Hinv.2.2.2.2 i u (by omega) hu⟩

end wps

end github_com.nikicat.formal_verification_eval.go.demo.pr1

end Perennial
