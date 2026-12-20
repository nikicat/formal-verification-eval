/-
The planted bugs of `go/demo` (sorted part), under the specs of
`FvEval/Proof/Sorted.lean`. EXPECTED TO FAIL: each attempt follows the
fixed version's proof and fails at the obligation its bug breaks.
`make goose-demo-check` counts the errors.
-/
module
public import FvEval.GeneratedProof.github_com.nikicat.formal_verification_eval.go.demo
public import FvEval.Proof.Sorted

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
namespace github_com.nikicat.formal_verification_eval.go.demo

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.demo.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.demo

instance arith_isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.nikicat.formal_verification_eval.go.arith :=
  define_is_pkg_init iprop(True)
instance arith_get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.nikicat.formal_verification_eval.go.arith :=
  build_get_is_pkg_init_wf
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

/-- Bug 1 (`Isqrt`): `mid*mid` wraps once `mid > 65535`, so `mid*mid <= n`
no longer means `mid² ≤ n`. The fixed version's invariant, `lo² ≤ n < (hi+1)²`,
is not preserved. -/
theorem wp_Isqrt (n : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! Isqrt)) (Val #n))
    {{ (r : w32), RET #r;
        ⌜uint.nat r * uint.nat r ≤ uint.nat n ∧ uint.nat n < (uint.nat r + 1) * (uint.nat r + 1)⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ lo hi : w32, "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hinv" ∷ ⌜uint.nat lo ≤ uint.nat hi ∧ uint.nat lo * uint.nat lo ≤ uint.nat n ∧
        uint.nat n < (uint.nat hi + 1) * (uint.nat hi + 1)⌝ : IProp GF) $$ [lo hi]
  · iexists W32 0, n; iframe; ipureintro
    refine ⟨by word, by word, ?_⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_self _)
  wp_for HI
  wp_if_destruct
  · generalize hm : lo + (hi - lo + W32 1) / W32 2 = m at *
    wp_if_destruct
    · -- `lo = mid`: the invariant needs `mid² ≤ n`, but the test was on
      -- `mid*mid` mod 2^32.
      have hsq : uint.nat m * uint.nat m ≤ uint.nat n := by word -- ✗ the bug
      wp_for_post; iframe; iexists m, hi; iframe; ipureintro
      refine ⟨?_, hsq, Hinv.2.2⟩
      subst hm; word
    · -- `hi = mid - 1`
      have hsq : uint.nat n < uint.nat m * uint.nat m := by
        have : uint.nat n < uint.nat (m * m) := by word
        have : uint.nat (m * m) ≤ uint.nat m * uint.nat m := by
          simp only [uint.nat, BitVec.toNat_mul]; exact Nat.mod_le _ _
        omega
      have hm0 : 0 < uint.nat m := by
        rcases Nat.eq_zero_or_pos (uint.nat m) with h | h
        · rw [h] at hsq; omega
        · exact h
      have hlm : uint.nat lo < uint.nat m := by
        rcases Nat.lt_or_ge (uint.nat lo) (uint.nat m) with h | h
        · exact h
        · have := Nat.mul_le_mul h h; omega
      have hmh : uint.nat m ≤ uint.nat hi := by subst hm; word
      wp_for_post; iframe; iexists lo, m - W32 1; iframe; ipureintro
      have hsub : uint.nat (m - W32 1) = uint.nat m - 1 := by word
      refine ⟨by omega, Hinv.2.1, ?_⟩
      rw [hsub, Nat.sub_add_cancel hm0]; exact hsq
  · iapply HΦ; ipureintro
    have : uint.nat lo = uint.nat hi := by word
    rw [this]; exact ⟨by rw [← this]; exact Hinv.2.1, Hinv.2.2⟩

/-- Bug 1, seen as a hang: for `n = MaxUint32`, `hi - lo + 1` wraps to 0, so
`mid` stays 0 and the loop never ends. Perennial's triples are partial
correctness, so this proof SUCCEEDS, with the postcondition `False`: a
triple says nothing about runs that do not return. -/
theorem wp_Isqrt_max_hangs :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! Isqrt)) (Val #(W32 4294967295)))
    {{ (r : w32), RET #r; ⌜False⌝ }} := by
  wp_start
  wp_auto
  ihave HI : ("lo" ∷ lo_ptr ↦ W32 0 ∗ "hi" ∷ hi_ptr ↦ W32 4294967295 : IProp GF) $$ [lo hi]
  · iframe
  wp_for HI
  -- both tests are on constants: `0 < MaxUint32`, and `mid*mid = 0 <= n`
  have h0 : W32 0 + (W32 4294967295 - W32 0 + W32 1) / W32 2 = W32 0 := by decide
  rw [h0]
  wp_for_post
  iframe
  isplitl [lo]
  · iexact lo
  · iexact hi

open github_com.nikicat.formal_verification_eval.go.sorted (Sorted IsLowerBound snat_eq Sorted.lt_upto Sorted.ge_from) in
/-- Bug 2 (`LowerBound`): starting at `hi = len(a) - 1` claims `a[len(a)-1] >= x`,
which nothing guarantees (and for an empty slice, `hi = -1 < lo`). The
fixed version's invariant fails at loop entry; the rest of the proof is the
fixed one. -/
theorem wp_LowerBound (s : GoSlice) (vs : List w32) (dq : DFrac) (x : w32) (hs : Sorted vs) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} vs }}
      (App (App (Val (@! LowerBound)) (Val #s)) (Val #x))
    {{ (r : w64), RET #r; s ↦*{dq} vs ∗ ⌜0 ≤ sint.Z r ∧ IsLowerBound vs x (sint.nat r)⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  ihave HI : (∃ lo hi : w64, "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z s.len ∧
        (∀ (i : Nat) (v : w32), i < sint.nat lo → vs[i]? = some v → uint.nat v < uint.nat x) ∧
        (∀ (i : Nat) (v : w32), sint.nat hi ≤ i → vs[i]? = some v → uint.nat x ≤ uint.nat v)⌝
      : IProp GF) $$ [lo hi]
  · iexists W64 0, s.len - W64 1; iframe; ipureintro
    have hinit : (∀ (i : Nat) (v : w32), sint.nat (s.len - W64 1) ≤ i → vs[i]? = some v →
        uint.nat x ≤ uint.nat v) ∧ sint.Z (W64 0) ≤ sint.Z (s.len - W64 1) := by
      refine ⟨fun i v hi hv => ?_, ?_⟩
      done -- ✗ the bug: nothing gives `x ≤ a[len(a)-1]`, nor `0 ≤ len(a) - 1`
    refine ⟨by word, hinit.2, by word, ?_, hinit.1⟩
    intro i v hi; simp only [show sint.nat (W64 0) = 0 by word] at hi; omega
  wp_for HI
  wp_if_destruct
  · have hlt : sint.Z lo < sint.Z hi := by
      first
      | (guard_hyp Hif :ₐ sint.Z lo < sint.Z hi; exact Hif)
      | exact of_decide_eq_true (go.intoVal_inj Hif)
    have hm : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) = sint.Z lo + (sint.Z hi - sint.Z lo) / 2 := by word
    generalize hmdef : lo + BitVec.sdiv (hi - lo) (W64 2) = m at *
    have hb1 : 0 ≤ sint.Z m := by omega
    have hb2 : sint.Z m < sint.Z s.len := by omega
    have hmn := snat_eq (x := m) hb1
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    simp only [hb1, hb2, _root_.and_self, ↓reduceIte]
    list_elem vs (sint.nat m) as v
    wp_apply wp_load_slice_index s (sint.Z m) vs _ v hb1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hv_lookup
    wp_if_destruct
    · have hm1 : sint.Z (m + W64 1) = sint.Z m + 1 := by word
      have hm1n := snat_eq (x := m + W64 1) (by omega)
      wp_for_post; iframe; iexists m + W64 1, hi; iframe; ipureintro
      refine ⟨by omega, by omega, Hinv.2.2.1, ?_, Hinv.2.2.2.2⟩
      intro i u hi hu
      exact hs.lt_upto Hv_lookup (by word) i u (by omega) hu
    · wp_for_post; iframe; iexists lo, m; iframe; ipureintro
      exact ⟨Hinv.1, by omega, by omega, Hinv.2.2.2.1, hs.ge_from Hv_lookup (by word)⟩
  · have hge : ¬ sint.Z lo < sint.Z hi := by
      first
      | (guard_hyp Hif :ₐ ¬ sint.Z lo < sint.Z hi; exact Hif)
      | exact fun h => Hif (by rw [decide_eq_true h])
    try (simp only [hge, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
    iapply HΦ; iframe; ipureintro
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    exact ⟨Hinv.1, by omega, Hinv.2.2.2.1, fun i u hi hu => Hinv.2.2.2.2 i u (by omega) hu⟩

/-- `go/demo`'s `SortedSet` has `go/sorted`'s lock invariant. -/
def sortedInv (s : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (vs : List w32),
    "data" ∷ (s.[SortedSet, go!"data"] ↦ sl : IProp GF) ∗ "Hsl" ∷ sl ↦* vs ∗
    "%Hs" ∷ ⌜sorted.Sorted vs ∧ vs.length ≤ 2 ^ 40⌝)

/-- Bug 3 (`InsertRacy`): the position is found under one critical section
and used under the next; in between another goroutine may insert, so `pos`
need not be the lower bound of `x` in the data the second section sees, and
inserting there need not keep it sorted. Releasing the lock needs the
invariant back: that is where the proof fails. -/
theorem wp_SortedSet_InsertRacy [sync.Assumptions] (s : Loc) (γ : internal.sync.LockNames) (x : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ sync.isMutex γ (s.[SortedSet, go!"mu"]) (sortedInv s) }}
      (App (Val (s @!! go.GoType.PointerType SortedSet.ty @!! go!"InsertRacy")) (Val #x))
    {{ RET #(); True }} := by
  wp_start as #Hmu
  wp_auto
  -- first critical section: find the position
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold sortedInv
  icases Hinv with ⟨%sl, %vs, data, Hsl, %Hs⟩
  wp_auto
  wp_apply sorted.wp_LowerBound sl vs (DFrac.own 1) x Hs.1 $$ [$Hsl] as %pos ⟨Hsl, %Hpos⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked data Hsl]
  · inext; iexists sl, vs; iframe; ipureintro; exact Hs
  -- second critical section: the data may have changed
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  icases Hinv with ⟨%sl', %vs', data, Hsl, %Hs'⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_if_destruct
  · have hple : sint.Z pos ≤ sint.Z sl'.len := Hif
    wp_if_destruct
    · have hmax : sint.Z sl'.len < 2 ^ 40 := by
        have h := Hif
        first
        | (have : sint.Z (W64 1099511627776) = 2 ^ 40 := by word); omega
        | (have h' := of_decide_eq_true (go.intoVal_inj h)
           have : sint.Z (W64 1099511627776) = 2 ^ 40 := by word
           omega)
      wp_apply sorted.wp_InsertAt sl' vs' (DFrac.own 1) pos x ⟨Hpos.1, hple⟩ hmax $$ [$Hsl]
        as %res ⟨-, Hres⟩
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked data Hres]
      · inext; iexists res, _; iframe; ipureintro
        refine ⟨?_, ?_⟩
        · -- the fixed proof's step: inserting at the lower bound keeps it sorted
          refine sorted.Sorted.insertAt Hs'.1 ?_
          -- `Hpos` says `pos` is the lower bound in `vs`, the data of the
          -- first critical section, not in `vs'`
          done -- ✗ the bug
        · have := sorted.snat_eq (x := sl'.len) Hlen.2
          have := sorted.snat_eq (x := pos) Hpos.1
          simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
          omega
      iapply HΦ; itrivial
    · wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked data Hsl]
      · inext; iexists sl', vs'; iframe; ipureintro; exact Hs'
      iapply HΦ; itrivial
  · wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked data Hsl]
    · inext; iexists sl', vs'; iframe; ipureintro; exact Hs'
    iapply HΦ; itrivial

end wps
end github_com.nikicat.formal_verification_eval.go.demo
end Perennial
