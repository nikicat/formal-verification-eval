/-
`go/intervalset` with Goose and Perennial: the specs say what set of values
the ranges hold, as `lean/` and `verus/` do for the Rust version.
-/
module
public import FvEval.GeneratedProof.github_com.nikicat.formal_verification_eval.go.intervalset

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
namespace github_com.nikicat.formal_verification_eval.go.intervalset

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.intervalset.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.intervalset

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

/-- `sint.nat` and `sint.Z` agree on nonnegative words, for `omega`. -/
theorem snat_eq {x : w64} (h : 0 ≤ sint.Z x) : (sint.nat x : Int) = sint.Z x :=
  Int.toNat_of_nonneg h

/-- The representation invariant: every range is non-empty, and each ends
before the next one starts (so touching ranges are merged). -/
def Valid (rs : List Range) : Prop :=
  (∀ (k : Nat) (r : Range), rs[k]? = some r → uint.nat r.Lo' < uint.nat r.Hi') ∧
  (∀ (k m : Nat) (r s : Range), k < m → rs[k]? = some r → rs[m]? = some s →
    uint.nat r.Hi' < uint.nat s.Lo')

/-- `y` is in one of the ranges. -/
def Mem (rs : List Range) (y : Nat) : Prop :=
  ∃ r ∈ rs, uint.nat r.Lo' ≤ y ∧ y < uint.nat r.Hi'

/-- In a valid list, the ends grow. -/
theorem Valid.hi_mono {rs : List Range} (hv : Valid rs) {k m : Nat} {r s : Range} (hkm : k ≤ m)
    (hr : rs[k]? = some r) (hs : rs[m]? = some s) : uint.nat r.Hi' ≤ uint.nat s.Hi' := by
  rcases Nat.lt_or_eq_of_le hkm with h | h
  · have := hv.2 k m r s h hr hs; have := hv.1 m s hs; omega
  · subst h; rw [hr] at hs; cases hs; exact Nat.le_refl _

/-- Load one field of a slice element: `wp_load` does not find the struct
points-to of a slice element through the field's `Access` instance, so these
open the element, take the field and close it again. -/
theorem wp_load_elem_Hi (sl : GoSlice) (i : Int) (rs : List Range) (dq : DFrac) (q : Range)
    (hpos : 0 ≤ i) :
    {{ (sl ↦*{dq} rs ∗ ⌜rs[i.toNat]? = some q⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.uint32)))
        (Val #(structFieldRef Range go!"Hi" (sliceIndexRef Range i sl))))
    {{ RET #q.Hi'; sl ↦*{dq} rs }} := by
  iintro %Φ ⟨Hs, %Hq⟩ HΦ
  icases ownSlice_elem_acc i q sl dq rs hpos Hq $$ Hs with ⟨Hq, Hclose⟩
  icases (AccessStrict.access_strict (self := Range.Range_access_load_Hi _ q dq)) $$ Hq with ⟨HHi, Hback⟩
  wp_apply IntoValTyped.wp_load (t := go.uint32) _ _ _ $$ HHi as HHi
  iapply HΦ
  ihave Hq' := Hback $$ HHi
  ihave Hs := Hclose $$ Hq'
  rw [list_set_lookup_self rs i.toNat q Hq]
  iexact Hs

theorem wp_load_elem_Lo (sl : GoSlice) (i : Int) (rs : List Range) (dq : DFrac) (q : Range)
    (hpos : 0 ≤ i) :
    {{ (sl ↦*{dq} rs ∗ ⌜rs[i.toNat]? = some q⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.uint32)))
        (Val #(structFieldRef Range go!"Lo" (sliceIndexRef Range i sl))))
    {{ RET #q.Lo'; sl ↦*{dq} rs }} := by
  iintro %Φ ⟨Hs, %Hq⟩ HΦ
  icases ownSlice_elem_acc i q sl dq rs hpos Hq $$ Hs with ⟨Hq, Hclose⟩
  icases (AccessStrict.access_strict (self := Range.Range_access_load_Lo _ q dq)) $$ Hq with ⟨HLo, Hback⟩
  wp_apply IntoValTyped.wp_load (t := go.uint32) _ _ _ $$ HLo as HLo
  iapply HΦ
  ihave Hq' := Hback $$ HLo
  ihave Hs := Hclose $$ Hq'
  rw [list_set_lookup_self rs i.toNat q Hq]
  iexact Hs

theorem wp_firstEndingAtOrAfter (s : GoSlice) (rs : List Range) (dq : DFrac) (x : w32)
    (hv : Valid rs) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (Val (@! firstEndingAtOrAfter)) (Val #s)) (Val #x))
    {{ (r : w64), RET #r; s ↦*{dq} rs ∗
        ⌜0 ≤ sint.Z r ∧ sint.nat r ≤ rs.length ∧
          (∀ (k : Nat) (q : Range), k < sint.nat r → rs[k]? = some q → uint.nat q.Hi' < uint.nat x) ∧
          (∀ (k : Nat) (q : Range), sint.nat r ≤ k → rs[k]? = some q → uint.nat x ≤ uint.nat q.Hi')⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  ihave HI : (∃ lo hi : w64, "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z s.len ∧
        (∀ (k : Nat) (q : Range), k < sint.nat lo → rs[k]? = some q → uint.nat q.Hi' < uint.nat x) ∧
        (∀ (k : Nat) (q : Range), sint.nat hi ≤ k → rs[k]? = some q → uint.nat x ≤ uint.nat q.Hi')⌝
      : IProp GF) $$ [lo hi]
  · iexists W64 0, s.len; iframe; ipureintro
    refine ⟨by word, by word, by word, ?_, ?_⟩
    · intro k q hk; simp only [show sint.nat (W64 0) = 0 by word] at hk; omega
    · intro k q hk hq
      simp [List.getElem?_eq_none (show rs.length ≤ k by omega)] at hq
  wp_for HI
  wp_if_destruct
  · have hlt : sint.Z lo < sint.Z hi := Hif
    have hm : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) = sint.Z lo + (sint.Z hi - sint.Z lo) / 2 := by word
    generalize hmdef : lo + BitVec.sdiv (hi - lo) (W64 2) = m at *
    have hb1 : 0 ≤ sint.Z m := by omega
    have hb2 : sint.Z m < sint.Z s.len := by omega
    have hmn := snat_eq (x := m) hb1
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    simp only [hb1, hb2, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat m) as q
    wp_pure
    wp_apply wp_load_elem_Hi s (sint.Z m) rs dq q hb1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    wp_if_destruct
    · -- `rs[mid].Hi < x`: `lo = mid + 1`
      have hm1 : sint.Z (m + W64 1) = sint.Z m + 1 := by word
      have hm1n := snat_eq (x := m + W64 1) (by omega)
      wp_for_post
      iframe
      iexists m + W64 1, hi
      iframe
      ipureintro
      refine ⟨by omega, by omega, Hinv.2.2.1, fun k q' hk hq' => ?_, Hinv.2.2.2.2⟩
      have := hv.hi_mono (show k ≤ sint.nat m by omega) hq' Hq_lookup
      have : uint.nat q.Hi' < uint.nat x := by word
      omega
    · -- `rs[mid].Hi >= x`: `hi = mid`
      wp_for_post
      iframe
      iexists lo, m
      iframe
      ipureintro
      refine ⟨Hinv.1, by omega, by omega, Hinv.2.2.2.1, fun k q' hk hq' => ?_⟩
      have := hv.hi_mono hk Hq_lookup hq'
      have : uint.nat x ≤ uint.nat q.Hi' := by word
      omega
  · -- the loop ends at `lo = hi`
    iapply HΦ
    iframe
    ipureintro
    have hlon := snat_eq (x := lo) Hinv.1
    have hhin := snat_eq (x := hi) (by omega)
    refine ⟨Hinv.1, by omega, Hinv.2.2.2.1, fun k q hk hq => Hinv.2.2.2.2 k q (by omega) hq⟩

/-- Only the first range ending at or after `x` can hold `x`. -/
theorem mem_iff_at {rs : List Range} (hv : Valid rs) {x : w32} {i : Nat}
    (hlt : ∀ (k : Nat) (q : Range), k < i → rs[k]? = some q → uint.nat q.Hi' < uint.nat x)
    (hge : ∀ (k : Nat) (q : Range), i ≤ k → rs[k]? = some q → uint.nat x ≤ uint.nat q.Hi') :
    Mem rs (uint.nat x) ↔
      ∃ q, rs[i]? = some q ∧ uint.nat q.Lo' ≤ uint.nat x ∧ uint.nat x < uint.nat q.Hi' := by
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
    rcases Nat.lt_trichotomy k i with h | h | h
    · have := hlt k r h hk; omega
    · subst h; exact ⟨r, hk, h1, h2⟩
    · obtain ⟨q, hq⟩ : ∃ q, rs[i]? = some q := by
        have : i < rs.length := by
          have := (List.getElem?_eq_some_iff.mp hk).1; omega
        exact ⟨_, List.getElem?_eq_getElem this⟩
      have := hv.2 i k q r h hq hk
      have := hge i q (Nat.le_refl _) hq
      omega
  · rintro ⟨q, hq, h1, h2⟩
    exact ⟨q, List.mem_of_getElem? hq, h1, h2⟩

theorem wp_Contains (s : GoSlice) (rs : List Range) (dq : DFrac) (x : w32) (hv : Valid rs) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (Val (@! Contains)) (Val #s)) (Val #x))
    {{ (b : Bool), RET #b; s ↦*{dq} rs ∗ ⌜b = true ↔ Mem rs (uint.nat x)⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  wp_apply wp_firstEndingAtOrAfter s rs dq x hv $$ [$Hs] as %i ⟨Hs, %Hi⟩
  have hin := snat_eq (x := i) Hi.1
  have hmem := mem_iff_at hv Hi.2.2.1 Hi.2.2.2
  wp_if_destruct
  · have hilen := Hif
    simp only [Hi.1, Hif, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat i) as q
    wp_pure
    wp_apply wp_load_elem_Lo s (sint.Z i) rs dq q Hi.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    wp_if_destruct
    · simp only [Hi.1, hilen, _root_.and_self, ↓reduceIte]
      wp_pure
      wp_apply wp_load_elem_Hi s (sint.Z i) rs dq q Hi.1 $$ [Hs] with Hs
      · iframe; ipureintro; exact Hq_lookup
      wp_if_destruct
      · -- `rs[i].Lo <= x < rs[i].Hi`
        iapply HΦ
        iframe
        ipureintro
        simp only [true_iff]
        exact hmem.mpr ⟨q, Hq_lookup, by word, by word⟩
      · iapply HΦ
        iframe
        ipureintro
        simp only [Bool.false_eq_true, false_iff]
        rw [hmem]
        rintro ⟨q', hq', _, h2⟩
        rw [Hq_lookup] at hq'; cases hq'
        exact Hif (by word)
    · iapply HΦ
      iframe
      ipureintro
      simp only [Bool.false_eq_true, false_iff]
      rw [hmem]
      rintro ⟨q', hq', h1, _⟩
      rw [Hq_lookup] at hq'; cases hq'
      exact Hif (by word)
  · -- `i = len(rs)`: no range holds `x`
    iapply HΦ
    iframe
    ipureintro
    simp only [Bool.false_eq_true, false_iff]
    rw [hmem]
    rintro ⟨q', hq', _⟩
    simp [List.getElem?_eq_none (show rs.length ≤ sint.nat i by omega)] at hq' 

/-! ## `InsertRange`: the merge, as a pure fact -/

/-- The second copy loop's index `k - j + i + 1`, without overflow. Stated
apart: `word` in the loop's own context, with all its hypotheses, does not
finish. -/
theorem sint_shift {k j i : w64} (h1 : 0 ≤ sint.Z i) (h2 : sint.Z i ≤ sint.Z j)
    (h3 : sint.Z j ≤ sint.Z k) (h4 : sint.Z k < 2 ^ 40) :
    sint.Z (k - j + i + W64 1) = sint.Z k - sint.Z j + sint.Z i + 1 := by word

/-- Indexing `rs[:i] ++ [M] ++ rs[j:]`. -/
theorem getElem?_merge (rs : List Range) (M : Range) {i : Nat} (j : Nat) (hi : i ≤ rs.length)
    (n : Nat) :
    (rs.take i ++ M :: rs.drop j)[n]? =
      if n < i then rs[n]? else if n = i then some M else rs[n - 1 - i + j]? := by
  have htl : (rs.take i).length = i := by simp; omega
  by_cases h1 : n < i
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]; simp [h1]
  · rw [List.getElem?_append_right (by omega), htl]
    by_cases h2 : n = i
    · subst h2; simp
    · simp only [h1, h2, ite_false]
      rw [show n - i = (n - i - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1; omega

/-- The three places an element of `rs[:i] ++ [M] ++ rs[j:]` comes from. -/
theorem merge_cases {rs : List Range} {M r : Range} {i j n : Nat} (hi : i ≤ rs.length)
    (h : (rs.take i ++ M :: rs.drop j)[n]? = some r) :
    (n < i ∧ rs[n]? = some r) ∨ (n = i ∧ r = M) ∨ (i < n ∧ rs[n - 1 - i + j]? = some r) := by
  rw [getElem?_merge rs M j hi] at h
  by_cases h1 : n < i
  · rw [if_pos h1] at h; exact Or.inl ⟨h1, h⟩
  · rw [if_neg h1] at h
    by_cases h2 : n = i
    · rw [if_pos h2] at h; cases h; exact Or.inr (Or.inl ⟨h2, rfl⟩)
    · rw [if_neg h2] at h; exact Or.inr (Or.inr ⟨by omega, h⟩)

/-- `Mem` by index. -/
theorem mem_iff_idx (rs : List Range) (y : Nat) :
    Mem rs y ↔ ∃ (k : Nat) (r : Range), rs[k]? = some r ∧ uint.nat r.Lo' ≤ y ∧ y < uint.nat r.Hi' := by
  constructor
  · rintro ⟨r, hr, h⟩; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr; exact ⟨k, r, hk, h⟩
  · rintro ⟨k, r, hk, h⟩; exact ⟨r, List.mem_of_getElem? hk, h⟩

/-- In a valid list, the starts grow. -/
theorem Valid.lo_mono {rs : List Range} (hv : Valid rs) {k m : Nat} {r s : Range} (hkm : k ≤ m)
    (hr : rs[k]? = some r) (hs : rs[m]? = some s) : uint.nat r.Lo' ≤ uint.nat s.Lo' := by
  rcases Nat.lt_or_eq_of_le hkm with h | h
  · have := hv.2 k m r s h hr hs; have := hv.1 k r hr; omega
  · subst h; rw [hr] at hs; cases hs; exact Nat.le_refl _

/-- The merge loop's invariant (Gobra's): the ranges `rs[i:j]` touch `[a, b]`
and lie inside `[lo, hi)`, which is `[a, b)` stretched to the first and last of them. -/
def MergeInv (rs : List Range) (a b : w32) (i j : Nat) (lo hi : w32) : Prop :=
  i ≤ j ∧ j ≤ rs.length ∧ uint.nat lo ≤ uint.nat a ∧ uint.nat b ≤ uint.nat hi ∧
  (∀ (k : Nat) (q : Range), i ≤ k → k < j → rs[k]? = some q →
    uint.nat lo ≤ uint.nat q.Lo' ∧ uint.nat q.Hi' ≤ uint.nat hi ∧ uint.nat q.Lo' ≤ uint.nat b) ∧
  (lo = a ∨ (i < j ∧ ∃ q, rs[i]? = some q ∧ q.Lo' = lo)) ∧
  (hi = b ∨ (i < j ∧ ∃ q, rs[j - 1]? = some q ∧ q.Hi' = hi))

theorem merge_init (rs : List Range) (a b : w32) {i : Nat} (hi : i ≤ rs.length) :
    MergeInv rs a b i i a b :=
  ⟨Nat.le_refl _, hi, Nat.le_refl _, Nat.le_refl _, fun k q h1 h2 => by omega,
    Or.inl rfl, Or.inl rfl⟩

/-- One step of the merge loop: `rs[j]` starts at or before `b`, and `lo` and
`hi` stretch to cover it. -/
theorem merge_step {rs : List Range} (hv : Valid rs) {a b lo hi lo' hi' : w32} {i j : Nat}
    {q : Range} (hinv : MergeInv rs a b i j lo hi) (hq : rs[j]? = some q)
    (hqb : uint.nat q.Lo' ≤ uint.nat b)
    (hlo : (lo' = q.Lo' ∧ uint.nat q.Lo' < uint.nat lo) ∨ (lo' = lo ∧ uint.nat lo ≤ uint.nat q.Lo'))
    (hhi : (hi' = q.Hi' ∧ uint.nat hi < uint.nat q.Hi') ∨ (hi' = hi ∧ uint.nat q.Hi' ≤ uint.nat hi)) :
    MergeInv rs a b i (j + 1) lo' hi' := by
  obtain ⟨hij, hj, hla, hbh, hmid, hlo', hhi'⟩ := hinv
  have hjl : j < rs.length := (List.getElem?_eq_some_iff.mp hq).1
  have hlo'le : uint.nat lo' ≤ uint.nat lo := by rcases hlo with ⟨rfl, h⟩ | ⟨rfl, _⟩ <;> omega
  have hlo'q : uint.nat lo' ≤ uint.nat q.Lo' := by rcases hlo with ⟨rfl, _⟩ | ⟨rfl, h⟩ <;> omega
  have hhi'ge : uint.nat hi ≤ uint.nat hi' := by rcases hhi with ⟨rfl, h⟩ | ⟨rfl, _⟩ <;> omega
  have hhi'q : uint.nat q.Hi' ≤ uint.nat hi' := by rcases hhi with ⟨rfl, _⟩ | ⟨rfl, h⟩ <;> omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro k r h1 h2 hr
    by_cases hk : k = j
    · subst hk; rw [hq] at hr; cases hr; exact ⟨hlo'q, hhi'q, hqb⟩
    · have := hmid k r h1 (by omega) hr; omega
  · rcases hlo with ⟨rfl, hlt⟩ | ⟨rfl, _⟩
    · -- `rs[j]` starts before `lo`: it is the first merged range, `j = i`
      by_cases hji : j = i
      · subst hji; exact Or.inr ⟨by omega, q, hq, rfl⟩
      · exfalso
        obtain ⟨t, ht⟩ : ∃ t, rs[i]? = some t := ⟨_, List.getElem?_eq_getElem (show i < rs.length by omega)⟩
        have := (hmid i t (Nat.le_refl _) (by omega) ht).1
        have := hv.lo_mono (show i ≤ j by omega) ht hq
        omega
    · rcases hlo' with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h2⟩
  · rcases hhi with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr ⟨by omega, q, by simpa using hq, rfl⟩
    · rcases hhi' with h | ⟨h1, t, ht, h3⟩
      · exact Or.inl h
      · -- impossible: `hi = rs[j-1].Hi < rs[j].Lo < rs[j].Hi ≤ hi`
        exfalso
        have h4 := hv.2 (j - 1) j t q (by omega) ht hq
        have := hv.1 j q hq
        rw [h3] at h4
        omega

/-- The merge loop's invariant and its exit condition (`rs[j]`, if any, starts
after `b`) make `rs[:i] ++ [lo, hi) ++ rs[j:]` valid, holding the values of
`rs` and of `[a, b)`. -/
theorem merge_correct {rs : List Range} (hv : Valid rs) {a b lo hi : w32} {i j : Nat}
    (hab : uint.nat a < uint.nat b)
    (hbefore : ∀ (k : Nat) (q : Range), k < i → rs[k]? = some q → uint.nat q.Hi' < uint.nat a)
    (hafter : ∀ (k : Nat) (q : Range), i ≤ k → rs[k]? = some q → uint.nat a ≤ uint.nat q.Hi')
    (hinv : MergeInv rs a b i j lo hi)
    (hend : ∀ q, rs[j]? = some q → uint.nat b < uint.nat q.Lo') :
    Valid (rs.take i ++ ⟨lo, hi⟩ :: rs.drop j) ∧
      ∀ y, Mem (rs.take i ++ ⟨lo, hi⟩ :: rs.drop j) y ↔
        Mem rs y ∨ (uint.nat a ≤ y ∧ y < uint.nat b) := by
  obtain ⟨hij, hj, hlo, hhi, hmid, hlo', hhi'⟩ := hinv
  have hi' : i ≤ rs.length := by omega
  have hlk := getElem?_merge rs ⟨lo, hi⟩ j hi'
  -- the merged range ends before the first range kept after it
  have hMend : ∀ (m : Nat) (s : Range), j ≤ m → rs[m]? = some s → uint.nat hi < uint.nat s.Lo' := by
    intro m s hm hs
    obtain ⟨t, ht⟩ : ∃ t, rs[j]? = some t := by
      have := (List.getElem?_eq_some_iff.mp hs).1
      exact ⟨_, List.getElem?_eq_getElem (show j < rs.length by omega)⟩
    rcases hhi' with h | ⟨hlt, q, hq, hqhi⟩
    · subst h; have := hend t ht; have := hv.lo_mono hm ht hs; omega
    · rw [← hqhi]; exact hv.2 (j - 1) m q s (by omega) hq hs
  -- the ranges kept before it end before it starts
  have hMstart : ∀ (k : Nat) (r : Range), k < i → rs[k]? = some r → uint.nat r.Hi' < uint.nat lo := by
    intro k r hk hr
    rcases hlo' with h | ⟨hlt, q, hq, hqlo⟩
    · subst h; exact hbefore k r hk hr
    · rw [← hqlo]; exact hv.2 k i r q hk hr hq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n r hr
    rcases merge_cases hi' hr with ⟨_, hr⟩ | ⟨_, rfl⟩ | ⟨_, hr⟩
    · exact hv.1 n r hr
    · simp; omega
    · exact hv.1 _ r hr
  · intro k m r s hkm hr hs
    rcases merge_cases hi' hr with ⟨hk, hr⟩ | ⟨hk, rfl⟩ | ⟨hk, hr⟩ <;>
    rcases merge_cases hi' hs with ⟨hm, hs⟩ | ⟨hm, rfl⟩ | ⟨hm, hs⟩
    · exact hv.2 k m r s hkm hr hs
    · exact hMstart k r hk hr
    · have := hv.2 k _ r s (by omega) hr hs; exact this
    · omega
    · omega
    · exact hMend _ s (by omega) hs
    · omega
    · omega
    · exact hv.2 _ _ r s (by omega) hr hs
  · intro y
    rw [mem_iff_idx, mem_iff_idx]
    constructor
    · rintro ⟨n, r, hr, h1, h2⟩
      rcases merge_cases hi' hr with ⟨_, hr⟩ | ⟨_, rfl⟩ | ⟨_, hr⟩
      · exact Or.inl ⟨n, r, hr, h1, h2⟩
      · simp only at h1 h2
        by_cases hya : y < uint.nat a
        · -- left of `[a, b)`: in the first merged range
          rcases hlo' with h | ⟨hlt, q, hq, hqlo⟩
          · subst h; omega
          · have := hafter i q (Nat.le_refl _) hq
            exact Or.inl ⟨i, q, hq, by rw [hqlo]; exact h1, by omega⟩
        · by_cases hyb : y < uint.nat b
          · exact Or.inr ⟨by omega, hyb⟩
          · -- right of `[a, b)`: in the last merged range
            rcases hhi' with h | ⟨hlt, q, hq, hqhi⟩
            · subst h; omega
            · have := (hmid (j - 1) q (by omega) (by omega) hq).2.2
              exact Or.inl ⟨j - 1, q, hq, by omega, by rw [hqhi]; exact h2⟩
      · exact Or.inl ⟨_, r, hr, h1, h2⟩
    · rintro (⟨k, r, hr, h1, h2⟩ | ⟨h1, h2⟩)
      · by_cases hk1 : k < i
        · exact ⟨k, r, by rw [hlk]; simp [hk1, hr], h1, h2⟩
        · by_cases hk2 : k < j
          · have := hmid k r (by omega) hk2 hr
            exact ⟨i, ⟨lo, hi⟩, by rw [hlk]; simp, by simp; omega, by simp; omega⟩
          · refine ⟨k - j + i + 1, r, ?_, h1, h2⟩
            rw [hlk, if_neg (by omega), if_neg (by omega)]
            rw [show k - j + i + 1 - 1 - i + j = k by omega]; exact hr
      · exact ⟨i, ⟨lo, hi⟩, by rw [hlk]; simp, by simp; omega, by simp; omega⟩

-- Load `rs[j0].Lo` (or `.Hi`) in `InsertRange`'s merge loop: discharge the
-- bounds check with `Hm` and `hjl`, compute the field address, load.
set_option hygiene false in
local macro "load_j0_Lo" : tactic => `(tactic| (
  simp only [Hm.1, hjl, _root_.and_self, ↓reduceIte]; wp_pure
  wp_apply wp_load_elem_Lo s (sint.Z j0) rs dq q Hm.1 $$ [Hs] with Hs
  (iframe; ipureintro; exact Hq_lookup)))
set_option hygiene false in
local macro "load_j0_Hi" : tactic => `(tactic| (
  simp only [Hm.1, hjl, _root_.and_self, ↓reduceIte]; wp_pure
  wp_apply wp_load_elem_Hi s (sint.Z j0) rs dq q Hm.1 $$ [Hs] with Hs
  (iframe; ipureintro; exact Hq_lookup)))

-- The rest of `InsertRange` after its merge loop, the same from both of the
-- loop's exits: `hend` says no range kept after `j0` starts at or before `b`.
set_option hygiene false in
local macro "post_merge" : tactic => `(tactic| (
  obtain ⟨hij, hjlen, -⟩ := Hm.2
  have hn : sint.Z (i0 + W64 1 + s.len - j0) = sint.Z i0 + 1 + sint.Z s.len - sint.Z j0 := by word
  wp_apply (wp_slice_make2 (V := Range) (i0 + W64 1 + s.len - j0)) as %res ⟨Hres, -⟩
  · ipureintro; omega
  have hnn := snat_eq (x := i0 + W64 1 + s.len - j0) (by omega)
  -- First copy loop: `res[k] = rs[k]` for `k < i0`.
  ihave HI : (∃ (k : w64) (ws : List Range),
      "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z i0 ∧
        ws.length = sint.nat i0 + 1 + rs.length - sint.nat j0 ∧
        ∀ m : Nat, m < sint.nat k → ws[m]? = rs[m]?⌝ : IProp GF) $$ [k Hres]
  · iexists W64 0, _
    iframe
    ipureintro
    refine ⟨by word, Hi.1, by rw [List.length_replicate]; omega, fun m hm => ?_⟩
    simp only [show sint.nat (W64 0) = 0 by word] at hm; omega
  wp_for HI
  wp_if_destruct
  · have hkn := snat_eq (x := k) Hk.1
    have hki : sint.Z k < sint.Z i0 := by
      first
      | (guard_hyp Hif :ₐ sint.Z k < sint.Z i0; exact Hif)
      | exact of_decide_eq_true (go.intoVal_inj Hif)
    have hb1 : sint.Z k < sint.Z s.len := by omega
    simp only [Hk.1, hb1, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat k) as q
    wp_apply wp_load_slice_index s (sint.Z k) rs dq q Hk.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    ihave %Hws := ownSlice_len _ _ _ $$ Hres
    have hb2 : sint.Z k < sint.Z res.len := by have := snat_eq (x := res.len) Hws.2; omega
    simp only [Hk.1, hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index res (sint.Z k) ws q $$ [Hres] with Hres
    · iframe; ipureintro; omega
    wp_for_post
    iframe
    iexists k + W64 1, ws.set (sint.nat k) q
    iframe
    ipureintro
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hk1n := snat_eq (x := k + W64 1) (by omega)
    refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun m hm => ?_⟩
    rw [List.getElem?_set]
    by_cases hm' : sint.nat k = m
    · subst hm'; simp [Hq_lookup]; omega
    · simp only [hm', ite_false]; exact Hk.2.2.2 m (by omega)
  · -- `res[i0] = Range{lo, hi}`
    have hkn := snat_eq (x := k) Hk.1
    have hki : ¬ sint.Z k < sint.Z i0 := by
      first
      | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z i0; exact Hif)
      | exact fun h => Hif (by rw [decide_eq_true h])
    ihave %Hws := ownSlice_len _ _ _ $$ Hres
    have hb : sint.Z i0 < sint.Z res.len := by have := snat_eq (x := res.len) Hws.2; omega
    try (simp only [hki, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
    simp only [Hi.1, hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index res (sint.Z i0) ws ⟨lo, hi⟩ $$ [Hres] with Hres
    · iframe; ipureintro; omega
    have hki' : sint.Z k = sint.Z i0 := by omega
    -- Second copy loop: `res[k - j0 + i0 + 1] = rs[k]` for `j0 <= k < len(rs)`.
    ihave HI : (∃ (k : w64) (ws : List Range),
        "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
        "%Hk" ∷ ⌜sint.Z j0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len ∧
          ws.length = sint.nat i0 + 1 + rs.length - sint.nat j0 ∧
          (∀ m : Nat, m < sint.nat i0 → ws[m]? = rs[m]?) ∧ ws[sint.nat i0]? = some ⟨lo, hi⟩ ∧
          ∀ m : Nat, sint.nat j0 ≤ m → m < sint.nat k →
            ws[m - sint.nat j0 + sint.nat i0 + 1]? = rs[m]?⌝ : IProp GF) $$ [k Hres]
    · iexists j0, _
      iframe
      ipureintro
      refine ⟨Int.le_refl _, by omega, by simp [Hk.2.2.1], fun m hm => ?_, ?_, fun m h1 h2 => by omega⟩
      · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2 m (by omega)
      · rw [List.getElem?_set_self (by omega)]
    wp_for HI
    have hkn := snat_eq (x := k) (by omega)
    wp_if_destruct
    · have hkl : sint.Z k < sint.Z s.len := by
        first
        | (guard_hyp Hif :ₐ sint.Z k < sint.Z s.len; exact Hif)
        | exact of_decide_eq_true (go.intoVal_inj Hif)
      simp only [show 0 ≤ sint.Z k by omega, hkl, _root_.and_self, ↓reduceIte]
      list_elem rs (sint.nat k) as q
      wp_apply wp_load_slice_index s (sint.Z k) rs dq q (by omega) $$ [Hs] with Hs
      · iframe; ipureintro; exact Hq_lookup
      ihave %Hws := ownSlice_len _ _ _ $$ Hres
      have hd := sint_shift (k := k) (j := j0) (i := i0) (by omega) (by omega) (by omega) (by omega)
      have hdn := snat_eq (x := k - j0 + i0 + W64 1) (by omega)
      have hb2 : sint.Z (k - j0 + i0 + W64 1) < sint.Z res.len := by
        have := snat_eq (x := res.len) Hws.2; omega
      simp only [show 0 ≤ sint.Z (k - j0 + i0 + W64 1) by omega, hb2, _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index res (sint.Z (k - j0 + i0 + W64 1)) ws q $$ [Hres] with Hres
      · iframe; ipureintro; omega
      wp_for_post
      iframe
      iexists k + W64 1, ws.set (sint.nat (k - j0 + i0 + W64 1)) q
      iframe
      ipureintro
      have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
      have hk1n := snat_eq (x := k + W64 1) (by omega)
      refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun m hm => ?_, ?_, fun m h1 h2 => ?_⟩
      · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.1 m hm
      · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2.1
      · by_cases hm : m = sint.nat k
        · subst hm
          rw [show sint.nat k - sint.nat j0 + sint.nat i0 + 1 = sint.nat (k - j0 + i0 + W64 1) by omega,
            List.getElem?_set_self (by omega), Hq_lookup]
        · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2.2 m h1 (by omega)
    · -- `k = len(rs)`: `res` is `rs[:i0] ++ [lo, hi) ++ rs[j0:]`
      have hkl : ¬ sint.Z k < sint.Z s.len := by
        first
        | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z s.len; exact Hif)
        | exact fun h => Hif (by rw [decide_eq_true h])
      have heq : ws = rs.take (sint.nat i0) ++ ⟨lo, hi⟩ :: rs.drop (sint.nat j0) := by
        apply List.ext_getElem?
        intro n
        rw [getElem?_merge rs ⟨lo, hi⟩ (sint.nat j0) Hi.2.1 n]
        by_cases h1 : n < sint.nat i0
        · rw [if_pos h1]; exact Hk.2.2.2.1 n h1
        · rw [if_neg h1]
          by_cases h2 : n = sint.nat i0
          · rw [if_pos h2, h2]; exact Hk.2.2.2.2.1
          · rw [if_neg h2]
            by_cases h3 : n - 1 - sint.nat i0 + sint.nat j0 < rs.length
            · have := Hk.2.2.2.2.2 (n - 1 - sint.nat i0 + sint.nat j0) (by omega) (by omega)
              rwa [show n - 1 - sint.nat i0 + sint.nat j0 - sint.nat j0 + sint.nat i0 + 1 = n by omega]
                at this
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      subst heq
      try (simp only [hkl, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
      iapply HΦ
      iframe
      ipureintro
      exact merge_correct hv hab Hi.2.2.1 Hi.2.2.2 Hm.2 hend
    done))

theorem wp_InsertRange (s : GoSlice) (rs : List Range) (dq : DFrac) (a b : w32) (hv : Valid rs)
    (hab : uint.nat a < uint.nat b) (hmax : sint.Z s.len < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (App (Val (@! InsertRange)) (Val #s)) (Val #a)) (Val #b))
    {{ (res : GoSlice), RET #res; s ↦*{dq} rs ∗ ∃ rs' : List Range, res ↦* rs' ∗
        ⌜Valid rs' ∧ ∀ y, Mem rs' y ↔ Mem rs y ∨ (uint.nat a ≤ y ∧ y < uint.nat b)⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  wp_apply wp_firstEndingAtOrAfter s rs dq a hv $$ [$Hs] as %i0 ⟨Hs, %Hi⟩
  have hi0n := snat_eq (x := i0) Hi.1
  ihave HI : (∃ (j0 : w64) (lo hi : w32),
      "j0" ∷ j0_ptr ↦ j0 ∗ "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗
      "%Hm" ∷ ⌜0 ≤ sint.Z j0 ∧ MergeInv rs a b (sint.nat i0) (sint.nat j0) lo hi⌝ : IProp GF)
      $$ [j0 lo hi]
  · iexists i0, a, b
    iframe
    ipureintro
    exact ⟨Hi.1, merge_init rs a b Hi.2.1⟩
  wp_for HI
  have hj0n := snat_eq (x := j0) Hm.1
  wp_if_destruct
  · have hjl := Hif
    simp only [Hm.1, hjl, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat j0) as q
    wp_pure
    wp_apply wp_load_elem_Lo s (sint.Z j0) rs dq q Hm.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    wp_if_destruct
    · have hqb : uint.nat q.Lo' ≤ uint.nat b := by
        have := of_decide_eq_true (go.intoVal_inj Hif); word
      have hj1 : sint.Z (j0 + W64 1) = sint.Z j0 + 1 := by word
      have hj1n := snat_eq (x := j0 + W64 1) (by omega)
      load_j0_Lo
      wp_if_destruct
      all_goals (try load_j0_Lo)
      all_goals load_j0_Hi
      all_goals wp_if_destruct
      all_goals (try load_j0_Hi)
      all_goals (
        wp_for_post
        iframe
        iexists j0 + W64 1, _, _
        iframe
        ipureintro
        refine ⟨by omega, ?_⟩
        rw [show sint.nat (j0 + W64 1) = sint.nat j0 + 1 by omega]
        exact merge_step hv Hm.2 Hq_lookup hqb
          (by first | exact Or.inl ⟨rfl, by word⟩ | exact Or.inr ⟨rfl, by word⟩)
          (by first | exact Or.inl ⟨rfl, by word⟩ | exact Or.inr ⟨rfl, by word⟩))
    · -- the loop stops at a range starting after `b`
      have hend : ∀ q', rs[sint.nat j0]? = some q' → uint.nat b < uint.nat q'.Lo' := by
        intro q' hq'
        rw [Hq_lookup] at hq'; cases hq'
        have : ¬ uint.Z q.Lo' ≤ uint.Z b := fun h => Hif (by rw [decide_eq_true h])
        word
      have hnot : ¬ uint.Z q.Lo' ≤ uint.Z b := fun h => Hif (by rw [decide_eq_true h])
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      post_merge
  · -- the loop stops at the end of `rs`
    have hend : ∀ q', rs[sint.nat j0]? = some q' → uint.nat b < uint.nat q'.Lo' := by
      intro q' hq'
      simp [List.getElem?_eq_none (show rs.length ≤ sint.nat j0 by omega)] at hq'
    post_merge

end wps
end github_com.nikicat.formal_verification_eval.go.intervalset
end Perennial
