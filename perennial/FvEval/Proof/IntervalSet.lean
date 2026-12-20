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

/-! ## `splice`: `rs[:i] ++ mid ++ rs[j:]` -/

/-- `splice`'s length, `i + len(mid) + len(rs) - j`, without overflow. -/
theorem sint_splice_len {i l n j : w64} (h1 : 0 ≤ sint.Z i) (h2 : sint.Z i ≤ sint.Z j)
    (h3 : sint.Z j ≤ sint.Z n) (h4 : sint.Z n < 2 ^ 40) (h5 : 0 ≤ sint.Z l) (h6 : sint.Z l < 2 ^ 40) :
    sint.Z (i + l + n - j) = sint.Z i + sint.Z l + sint.Z n - sint.Z j := by word

/-- The middle copy loop's index `i + k`, without overflow. -/
theorem sint_add_idx {i k : w64} (h1 : 0 ≤ sint.Z i) (h2 : sint.Z i < 2 ^ 40)
    (h3 : 0 ≤ sint.Z k) (h4 : sint.Z k < 2 ^ 40) :
    sint.Z (i + k) = sint.Z i + sint.Z k := by word

/-- The last copy loop's index `k - j + i + len(mid)`, without overflow. -/
theorem sint_shift_by {k j i l : w64} (h1 : 0 ≤ sint.Z i) (h2 : sint.Z i ≤ sint.Z j)
    (h3 : sint.Z j ≤ sint.Z k) (h4 : sint.Z k < 2 ^ 40) (h5 : 0 ≤ sint.Z l) (h6 : sint.Z l < 2 ^ 40) :
    sint.Z (k - j + i + l) = sint.Z k - sint.Z j + sint.Z i + sint.Z l := by word

/-- Indexing `rs[:i] ++ ms ++ rs[j:]`. -/
theorem getElem?_splice (rs ms : List Range) {i : Nat} (j : Nat) (hi : i ≤ rs.length) (n : Nat) :
    (rs.take i ++ ms ++ rs.drop j)[n]? =
      if n < i then rs[n]? else if n < i + ms.length then ms[n - i]? else rs[n - i - ms.length + j]? := by
  have htl : (rs.take i).length = i := by simp; omega
  by_cases h1 : n < i
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take]; simp [h1]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), htl]
    by_cases h2 : n < i + ms.length
    · rw [List.getElem?_append_left (by omega)]; simp [h1, h2]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; simp only [h1, h2, ite_false]
      congr 1; omega

theorem wp_splice (s : GoSlice) (rs : List Range) (dq : DFrac) (m : GoSlice) (ms : List Range)
    (dm : DFrac) (i j : w64) (hi : 0 ≤ sint.Z i) (hij : sint.Z i ≤ sint.Z j)
    (hj : sint.Z j ≤ sint.Z s.len) (hmax : sint.Z s.len < 2 ^ 40) (hms : ms.length < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (@! splice)) (Val #s)) (Val #i)) (Val #m)) (Val #j))
    {{ (res : GoSlice), RET #res; s ↦*{dq} rs ∗ m ↦*{dm} ms ∗
        res ↦* (rs.take (sint.nat i) ++ ms ++ rs.drop (sint.nat j)) }} := by
  wp_start as ⟨Hs, Hm⟩
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hmlen := ownSlice_len _ _ _ $$ Hm
  have hlen' := snat_eq (x := s.len) Hlen.2
  have hmlen' := snat_eq (x := m.len) Hmlen.2
  have hml : sint.Z m.len < 2 ^ 40 := by omega
  have hin := snat_eq (x := i) hi
  have hjn := snat_eq (x := j) (by omega)
  have hn := sint_splice_len (l := m.len) hi hij hj hmax Hmlen.2 hml
  wp_apply (wp_slice_make2 (V := Range) (i + m.len + s.len - j)) as %res ⟨Hres, -⟩
  · ipureintro; omega
  have hnn := snat_eq (x := i + m.len + s.len - j) (by omega)
  -- First loop: `res[k] = rs[k]` for `k < i`.
  ihave HI : (∃ (k : w64) (ws : List Range),
      "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z i ∧
        ws.length = sint.nat i + ms.length + rs.length - sint.nat j ∧
        ∀ x : Nat, x < sint.nat k → ws[x]? = rs[x]?⌝ : IProp GF) $$ [k Hres]
  · iexists W64 0, _
    iframe
    ipureintro
    refine ⟨by word, hi, by rw [List.length_replicate]; omega, fun x hx => ?_⟩
    simp only [show sint.nat (W64 0) = 0 by word] at hx; omega
  wp_for HI
  wp_if_destruct
  · have hkn := snat_eq (x := k) Hk.1
    have hki : sint.Z k < sint.Z i := by
      first
      | (guard_hyp Hif :ₐ sint.Z k < sint.Z i; exact Hif)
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
    refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun x hx => ?_⟩
    rw [List.getElem?_set]
    by_cases hx' : sint.nat k = x
    · subst hx'; simp [Hq_lookup]; omega
    · simp only [hx', ite_false]; exact Hk.2.2.2 x (by omega)
  · have hkn := snat_eq (x := k) Hk.1
    have hki : ¬ sint.Z k < sint.Z i := by
      first
      | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z i; exact Hif)
      | exact fun h => Hif (by rw [decide_eq_true h])
    try (simp only [hki, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
    have hki' : sint.Z k = sint.Z i := by omega
    -- Second loop: `res[i + k] = mid[k]` for `k < len(mid)`.
    ihave HI : (∃ (k : w64) (ws : List Range),
        "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z m.len ∧
          ws.length = sint.nat i + ms.length + rs.length - sint.nat j ∧
          (∀ x : Nat, x < sint.nat i → ws[x]? = rs[x]?) ∧
          ∀ x : Nat, x < sint.nat k → ws[sint.nat i + x]? = ms[x]?⌝ : IProp GF) $$ [k Hres]
    · iexists W64 0, _
      iframe
      ipureintro
      refine ⟨by word, Hmlen.2, Hk.2.2.1, fun x hx => Hk.2.2.2 x (by omega), fun x hx => ?_⟩
      simp only [show sint.nat (W64 0) = 0 by word] at hx; omega
    wp_for HI
    wp_if_destruct
    · have hkn := snat_eq (x := k) Hk.1
      have hkm : sint.Z k < sint.Z m.len := by
        first
        | (guard_hyp Hif :ₐ sint.Z k < sint.Z m.len; exact Hif)
        | exact of_decide_eq_true (go.intoVal_inj Hif)
      simp only [Hk.1, hkm, _root_.and_self, ↓reduceIte]
      list_elem ms (sint.nat k) as q
      wp_apply wp_load_slice_index m (sint.Z k) ms dm q Hk.1 $$ [Hm] with Hm
      · iframe; ipureintro; exact Hq_lookup
      ihave %Hws := ownSlice_len _ _ _ $$ Hres
      have hd := sint_add_idx (i := i) (k := k) hi (by omega) Hk.1 (by omega)
      have hdn := snat_eq (x := i + k) (by omega)
      have hb2 : sint.Z (i + k) < sint.Z res.len := by
        have := snat_eq (x := res.len) Hws.2; omega
      simp only [show 0 ≤ sint.Z (i + k) by omega, hb2, _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index res (sint.Z (i + k)) ws q $$ [Hres] with Hres
      · iframe; ipureintro; omega
      wp_for_post
      iframe
      iexists k + W64 1, ws.set (sint.nat (i + k)) q
      iframe
      ipureintro
      have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
      have hk1n := snat_eq (x := k + W64 1) (by omega)
      refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun x hx => ?_, fun x hx => ?_⟩
      · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.1 x hx
      · by_cases hx' : x = sint.nat k
        · subst hx'
          rw [show sint.nat i + sint.nat k = sint.nat (i + k) by omega,
            List.getElem?_set_self (by omega), Hq_lookup]
        · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2 x (by omega)
    · have hkn := snat_eq (x := k) Hk.1
      have hkm : ¬ sint.Z k < sint.Z m.len := by
        first
        | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z m.len; exact Hif)
        | exact fun h => Hif (by rw [decide_eq_true h])
      try (simp only [hkm, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
      have hkm' : sint.Z k = sint.Z m.len := by omega
      -- Third loop: `res[k - j + i + len(mid)] = rs[k]` for `j <= k < len(rs)`.
      ihave HI : (∃ (k : w64) (ws : List Range),
          "k" ∷ k_ptr ↦ k ∗ "Hres" ∷ res ↦* ws ∗
          "%Hk" ∷ ⌜sint.Z j ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len ∧
            ws.length = sint.nat i + ms.length + rs.length - sint.nat j ∧
            (∀ x : Nat, x < sint.nat i → ws[x]? = rs[x]?) ∧
            (∀ x : Nat, x < ms.length → ws[sint.nat i + x]? = ms[x]?) ∧
            ∀ x : Nat, sint.nat j ≤ x → x < sint.nat k →
              ws[x - sint.nat j + sint.nat i + ms.length]? = rs[x]?⌝ : IProp GF) $$ [k Hres]
      · iexists j, _
        iframe
        ipureintro
        refine ⟨Int.le_refl _, hj, Hk.2.2.1, Hk.2.2.2.1, fun x hx => Hk.2.2.2.2 x (by omega),
          fun x h1 h2 => by omega⟩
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
        have hd := sint_shift_by (k := k) (j := j) (i := i) (l := m.len) hi hij Hk.1 (by omega)
          Hmlen.2 hml
        have hdn := snat_eq (x := k - j + i + m.len) (by omega)
        have hb2 : sint.Z (k - j + i + m.len) < sint.Z res.len := by
          have := snat_eq (x := res.len) Hws.2; omega
        simp only [show 0 ≤ sint.Z (k - j + i + m.len) by omega, hb2, _root_.and_self, ↓reduceIte]
        wp_apply wp_store_slice_index res (sint.Z (k - j + i + m.len)) ws q $$ [Hres] with Hres
        · iframe; ipureintro; omega
        wp_for_post
        iframe
        iexists k + W64 1, ws.set (sint.nat (k - j + i + m.len)) q
        iframe
        ipureintro
        have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
        have hk1n := snat_eq (x := k + W64 1) (by omega)
        refine ⟨by omega, by omega, by simp [Hk.2.2.1], fun x hx => ?_, fun x hx => ?_,
          fun x h1 h2 => ?_⟩
        · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.1 x hx
        · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2.1 x hx
        · by_cases hx : x = sint.nat k
          · subst hx
            rw [show sint.nat k - sint.nat j + sint.nat i + ms.length = sint.nat (k - j + i + m.len) by omega,
              List.getElem?_set_self (by omega), Hq_lookup]
          · rw [List.getElem?_set_ne (by omega)]; exact Hk.2.2.2.2.2 x h1 (by omega)
      · have hkl : ¬ sint.Z k < sint.Z s.len := by
          first
          | (guard_hyp Hif :ₐ ¬ sint.Z k < sint.Z s.len; exact Hif)
          | exact fun h => Hif (by rw [decide_eq_true h])
        have heq : ws = rs.take (sint.nat i) ++ ms ++ rs.drop (sint.nat j) := by
          apply List.ext_getElem?
          intro n
          rw [getElem?_splice rs ms (sint.nat j) (by omega) n]
          by_cases h1 : n < sint.nat i
          · rw [if_pos h1]; exact Hk.2.2.2.1 n h1
          · rw [if_neg h1]
            by_cases h2 : n < sint.nat i + ms.length
            · rw [if_pos h2]
              have := Hk.2.2.2.2.1 (n - sint.nat i) (by omega)
              rwa [show sint.nat i + (n - sint.nat i) = n by omega] at this
            · rw [if_neg h2]
              by_cases h3 : n - sint.nat i - ms.length + sint.nat j < rs.length
              · have := Hk.2.2.2.2.2 (n - sint.nat i - ms.length + sint.nat j) (by omega) (by omega)
                rwa [show n - sint.nat i - ms.length + sint.nat j - sint.nat j + sint.nat i
                    + ms.length = n by omega] at this
              · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        subst heq
        try (simp only [hkl, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
        iapply HΦ
        iframe

/-! ## `RemoveRange`: the cut, as a pure fact -/

theorem take_lookup {rs : List Range} {i k : Nat} {r : Range} (h : (rs.take i)[k]? = some r) :
    k < i ∧ rs[k]? = some r := by
  rw [List.getElem?_take] at h
  by_cases hk : k < i
  · rw [if_pos hk] at h; exact ⟨hk, h⟩
  · rw [if_neg hk] at h; cases h

theorem mem_take {rs : List Range} {i : Nat} {r : Range} :
    r ∈ rs.take i ↔ ∃ k, k < i ∧ rs[k]? = some r := by
  constructor
  · intro h; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h; exact ⟨k, take_lookup hk⟩
  · rintro ⟨k, hk, hr⟩
    exact List.mem_of_getElem? (by rw [List.getElem?_take, if_pos hk]; exact hr)

theorem mem_drop {rs : List Range} {j : Nat} {r : Range} :
    r ∈ rs.drop j ↔ ∃ k, j ≤ k ∧ rs[k]? = some r := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
    rw [List.getElem?_drop] at hk
    exact ⟨j + k, by omega, hk⟩
  · rintro ⟨k, hk, hr⟩
    exact List.mem_of_getElem? (by rw [List.getElem?_drop, show j + (k - j) = k by omega]; exact hr)

theorem Valid.take {rs : List Range} (hv : Valid rs) (i : Nat) : Valid (rs.take i) :=
  ⟨fun k r h => hv.1 k r (take_lookup h).2,
   fun k m r s hkm hr hs => hv.2 k m r s hkm (take_lookup hr).2 (take_lookup hs).2⟩

theorem Valid.drop {rs : List Range} (hv : Valid rs) (j : Nat) : Valid (rs.drop j) := by
  refine ⟨fun k r h => ?_, fun k m r s hkm hr hs => ?_⟩
  · rw [List.getElem?_drop] at h; exact hv.1 _ r h
  · rw [List.getElem?_drop] at hr hs; exact hv.2 _ _ r s (by omega) hr hs

theorem Valid.append {l1 l2 : List Range} (h1 : Valid l1) (h2 : Valid l2)
    (hx : ∀ r ∈ l1, ∀ s ∈ l2, uint.nat r.Hi' < uint.nat s.Lo') : Valid (l1 ++ l2) := by
  constructor
  · intro k r h
    by_cases hk : k < l1.length
    · rw [List.getElem?_append_left hk] at h; exact h1.1 k r h
    · rw [List.getElem?_append_right (by omega)] at h; exact h2.1 _ r h
  · intro k m r s hkm hr hs
    by_cases hm : m < l1.length
    · rw [List.getElem?_append_left (by omega)] at hr
      rw [List.getElem?_append_left hm] at hs
      exact h1.2 k m r s hkm hr hs
    · rw [List.getElem?_append_right (by omega)] at hs
      by_cases hk : k < l1.length
      · rw [List.getElem?_append_left hk] at hr
        exact hx r (List.mem_of_getElem? hr) s (List.mem_of_getElem? hs)
      · rw [List.getElem?_append_right (by omega)] at hr
        exact h2.2 _ _ r s (by omega) hr hs

/-- A list of at most one non-empty range is valid. -/
theorem valid_of_length_le_one {l : List Range} (h1 : ∀ r ∈ l, uint.nat r.Lo' < uint.nat r.Hi')
    (h2 : l.length ≤ 1) : Valid l := by
  refine ⟨fun k r h => h1 r (List.mem_of_getElem? h), fun k m r s hkm _ hs => ?_⟩
  rcases Nat.lt_or_ge m l.length with h | h
  · omega
  · rw [List.getElem?_eq_none h] at hs; cases hs

theorem Mem.append_iff {l1 l2 : List Range} {y : Nat} : Mem (l1 ++ l2) y ↔ Mem l1 y ∨ Mem l2 y := by
  unfold Mem
  constructor
  · rintro ⟨r, hr, h⟩
    rcases List.mem_append.mp hr with h' | h'
    · exact Or.inl ⟨r, h', h⟩
    · exact Or.inr ⟨r, h', h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, List.mem_append.mpr (Or.inl hr), h⟩
    · exact ⟨r, List.mem_append.mpr (Or.inr hr), h⟩

/-- What `trim` keeps of `rs[i]`: its part before `a`, if not empty. -/
def lpiece (rs : List Range) (i j : Nat) (a : w32) : List Range :=
  if i < j then
    match rs[i]? with
    | some f => if uint.nat f.Lo' < uint.nat a then [⟨f.Lo', a⟩] else []
    | none => []
  else []

/-- What `trim` keeps of `rs[j-1]`: its part from `b` on, if not empty. -/
def rpiece (rs : List Range) (i j : Nat) (b : w32) : List Range :=
  if i < j then
    match rs[j - 1]? with
    | some l => if uint.nat b < uint.nat l.Hi' then [⟨b, l.Hi'⟩] else []
    | none => []
  else []

theorem mem_lpiece {rs : List Range} {i j : Nat} {a : w32} {t : Range} :
    t ∈ lpiece rs i j a ↔
      ∃ f, i < j ∧ rs[i]? = some f ∧ uint.nat f.Lo' < uint.nat a ∧ t = ⟨f.Lo', a⟩ := by
  unfold lpiece
  by_cases hij : i < j
  · cases hf : rs[i]? with
    | none => simp [hij]
    | some f =>
      by_cases hc : uint.nat f.Lo' < uint.nat a
      · simp [hij, hc]
      · simp [hij, hc]
  · simp [hij]

theorem mem_rpiece {rs : List Range} {i j : Nat} {b : w32} {t : Range} :
    t ∈ rpiece rs i j b ↔
      ∃ l, i < j ∧ rs[j - 1]? = some l ∧ uint.nat b < uint.nat l.Hi' ∧ t = ⟨b, l.Hi'⟩ := by
  unfold rpiece
  by_cases hij : i < j
  · cases hl : rs[j - 1]? with
    | none => simp [hij]
    | some l =>
      by_cases hc : uint.nat b < uint.nat l.Hi'
      · simp [hij, hc]
      · simp [hij, hc]
  · simp [hij]

theorem lpiece_length (rs : List Range) (i j : Nat) (a : w32) : (lpiece rs i j a).length ≤ 1 := by
  unfold lpiece
  by_cases hij : i < j
  · cases hf : rs[i]? with
    | none => simp [hij]
    | some f => by_cases hc : uint.nat f.Lo' < uint.nat a <;> simp [hij, hc]
  · simp [hij]

theorem rpiece_length (rs : List Range) (i j : Nat) (b : w32) : (rpiece rs i j b).length ≤ 1 := by
  unfold rpiece
  by_cases hij : i < j
  · cases hl : rs[j - 1]? with
    | none => simp [hij]
    | some l => by_cases hc : uint.nat b < uint.nat l.Hi' <;> simp [hij, hc]
  · simp [hij]

theorem remove_correct {rs : List Range} (hv : Valid rs) {a b : w32}
    (hab : uint.nat a < uint.nat b) {i j : Nat} (hij : i ≤ j) (hjl : j ≤ rs.length)
    (hbefore : ∀ k q, k < i → rs[k]? = some q → uint.nat q.Hi' < uint.nat a)
    (hafter : ∀ k q, i ≤ k → rs[k]? = some q → uint.nat a ≤ uint.nat q.Hi')
    (hin : ∀ k q, i ≤ k → k < j → rs[k]? = some q → uint.nat q.Lo' < uint.nat b)
    (hend : ∀ k q, j ≤ k → rs[k]? = some q → uint.nat b ≤ uint.nat q.Lo') :
    Valid (rs.take i ++ (lpiece rs i j a ++ rpiece rs i j b) ++ rs.drop j) ∧
    ∀ y, Mem (rs.take i ++ (lpiece rs i j a ++ rpiece rs i j b) ++ rs.drop j) y ↔
      Mem rs y ∧ ¬ (uint.nat a ≤ y ∧ y < uint.nat b) := by
  have hL : Valid (lpiece rs i j a) := valid_of_length_le_one (fun t ht => by
    obtain ⟨f, -, -, hc, rfl⟩ := mem_lpiece.mp ht; exact hc) (lpiece_length rs i j a)
  have hR : Valid (rpiece rs i j b) := valid_of_length_le_one (fun t ht => by
    obtain ⟨l, -, -, hc, rfl⟩ := mem_rpiece.mp ht; exact hc) (rpiece_length rs i j b)
  constructor
  · refine Valid.append (Valid.append (hv.take i) (Valid.append hL hR ?_) ?_) (hv.drop j) ?_
    · intro t ht s hs
      obtain ⟨f, -, -, -, rfl⟩ := mem_lpiece.mp ht
      obtain ⟨l, -, -, -, rfl⟩ := mem_rpiece.mp hs
      exact hab
    · intro r hr t ht
      obtain ⟨k, hk, hrk⟩ := mem_take.mp hr
      have hra := hbefore k r hk hrk
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨f, hij', hf, -, rfl⟩ := mem_lpiece.mp ht
        exact hv.2 k i r f hk hrk hf
      · obtain ⟨l, -, -, -, rfl⟩ := mem_rpiece.mp ht
        show uint.nat r.Hi' < uint.nat b
        omega
    · intro r hr s hs
      obtain ⟨m, hm, hsm⟩ := mem_drop.mp hs
      have hbs := hend m s hm hsm
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨k, hk, hrk⟩ := mem_take.mp hr
        exact hv.2 k m r s (by omega) hrk hsm
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨f, -, -, -, rfl⟩ := mem_lpiece.mp hr
          show uint.nat a < uint.nat s.Lo'
          omega
        · obtain ⟨l, hij', hl, -, rfl⟩ := mem_rpiece.mp hr
          exact hv.2 (j - 1) m l s (by omega) hl hsm
  · intro y
    simp only [Mem.append_iff]
    constructor
    · rintro ((hP | hL' | hR') | hS)
      · obtain ⟨r, hr, h1, h2⟩ := hP
        obtain ⟨k, hk, hrk⟩ := mem_take.mp hr
        have := hbefore k r hk hrk
        exact ⟨⟨r, List.mem_of_getElem? hrk, h1, h2⟩, by omega⟩
      · obtain ⟨t, ht, h1, h2⟩ := hL'
        obtain ⟨f, hij', hf, hc, rfl⟩ := mem_lpiece.mp ht
        have := hafter i f (Nat.le_refl _) hf
        exact ⟨⟨f, List.mem_of_getElem? hf, h1, by simp at h2; omega⟩, by simp at h2; omega⟩
      · obtain ⟨t, ht, h1, h2⟩ := hR'
        obtain ⟨l, hij', hl, hc, rfl⟩ := mem_rpiece.mp ht
        have := hin (j - 1) l (by omega) (by omega) hl
        exact ⟨⟨l, List.mem_of_getElem? hl, by simp at h1; omega, h2⟩, by simp at h1; omega⟩
      · obtain ⟨r, hr, h1, h2⟩ := hS
        obtain ⟨m, hm, hrm⟩ := mem_drop.mp hr
        have := hend m r hm hrm
        exact ⟨⟨r, List.mem_of_getElem? hrm, h1, h2⟩, by omega⟩
    · rintro ⟨hy, hnot⟩
      obtain ⟨k, r, hrk, h1, h2⟩ := (mem_iff_idx rs y).mp hy
      have hkl : k < rs.length := by
        rcases Nat.lt_or_ge k rs.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hrk; cases hrk
      by_cases hki : k < i
      · exact Or.inl (Or.inl ⟨r, mem_take.mpr ⟨k, hki, hrk⟩, h1, h2⟩)
      by_cases hkj : j ≤ k
      · exact Or.inr ⟨r, mem_drop.mpr ⟨k, hkj, hrk⟩, h1, h2⟩
      by_cases hya : y < uint.nat a
      · -- `rs[k]` holds a value before `a`, so it is `rs[i]`
        have hki' : k = i := by
          rcases Nat.lt_or_ge i k with h | h
          · have hf : rs[i]? = some rs[i] := List.getElem?_eq_getElem (by omega)
            have := hv.2 i k rs[i] r h hf hrk
            have := hafter i rs[i] (Nat.le_refl _) hf
            omega
          · omega
        subst hki'
        refine Or.inl (Or.inr (Or.inl ⟨⟨r.Lo', a⟩, mem_lpiece.mpr ⟨r, by omega, hrk, by omega, rfl⟩,
          h1, hya⟩))
      · -- otherwise it holds a value from `b` on, so it is `rs[j-1]`
        have hyb : uint.nat b ≤ y := by omega
        have hkj' : k = j - 1 := by
          rcases Nat.lt_or_ge k (j - 1) with h | h
          · have hl : rs[j - 1]? = some rs[j - 1] := List.getElem?_eq_getElem (by omega)
            have := hv.2 k (j - 1) r rs[j - 1] h hrk hl
            have := hin (j - 1) rs[j - 1] (by omega) (by omega) hl
            omega
          · omega
        subst hkj'
        exact Or.inl (Or.inr (Or.inr ⟨⟨b, r.Hi'⟩, mem_rpiece.mpr ⟨r, by omega, hrk, by omega, rfl⟩,
          hyb, h2⟩))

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
  wp_apply wp_slice_literal (V := Range) [⟨lo, hi⟩]
  isplitr
  · ipureintro; rfl
  iintro %ml ⟨Hml, -⟩
  try wp_auto
  wp_apply wp_splice s rs dq _ [⟨lo, hi⟩] (DFrac.own 1) i0 j0 Hi.1 (by omega) (by omega) hmax
    (by simp) $$ [Hs Hml] as %res ⟨Hs, Hml, Hres⟩
  · iframe
  iapply HΦ
  iframe
  ipureintro
  have := merge_correct hv hab Hi.2.2.1 Hi.2.2.2 Hm.2 hend
  simpa only [List.append_assoc, List.singleton_append] using this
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

/-! ## `RemoveRange` -/

theorem wp_firstStartingFrom (s : GoSlice) (rs : List Range) (dq : DFrac) (i : w64) (b : w32)
    (hv : Valid rs) (hi : 0 ≤ sint.Z i) (hil : sint.Z i ≤ sint.Z s.len) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (App (Val (@! firstStartingFrom)) (Val #s)) (Val #i)) (Val #b))
    {{ (j : w64), RET #j; s ↦*{dq} rs ∗
        ⌜sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.len ∧
          (∀ (k : Nat) (q : Range), sint.nat i ≤ k → k < sint.nat j → rs[k]? = some q →
            uint.nat q.Lo' < uint.nat b) ∧
          (∀ (k : Nat) (q : Range), sint.nat j ≤ k → rs[k]? = some q → uint.nat b ≤ uint.nat q.Lo')⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  have hin := snat_eq (x := i) hi
  ihave HI : (∃ (j : w64), "j" ∷ j_ptr ↦ j ∗
      "%Hj" ∷ ⌜sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.len ∧
        ∀ (k : Nat) (q : Range), sint.nat i ≤ k → k < sint.nat j → rs[k]? = some q →
          uint.nat q.Lo' < uint.nat b⌝ : IProp GF) $$ [j]
  · iexists i
    iframe
    ipureintro
    exact ⟨Int.le_refl _, hil, fun k q h1 h2 => by omega⟩
  wp_for HI
  have hjn := snat_eq (x := j) (by omega)
  wp_if_destruct
  · have hjl := Hif
    have hj0 : 0 ≤ sint.Z j := by omega
    simp only [hj0, hjl, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat j) as q
    wp_pure
    wp_apply wp_load_elem_Lo s (sint.Z j) rs dq q hj0 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hq_lookup
    wp_if_destruct
    · have hqb : uint.nat q.Lo' < uint.nat b := by
        first
        | (have := of_decide_eq_true (go.intoVal_inj Hif); word)
        | word
      have hj1 : sint.Z (j + W64 1) = sint.Z j + 1 := by word
      have hj1n := snat_eq (x := j + W64 1) (by omega)
      wp_for_post
      iframe
      iexists j + W64 1
      iframe
      ipureintro
      refine ⟨by omega, by omega, fun k q' h1 h2 hq' => ?_⟩
      by_cases hk : k = sint.nat j
      · subst hk; rw [Hq_lookup] at hq'; cases hq'; exact hqb
      · exact Hj.2.2 k q' h1 (by omega) hq'
    · -- the loop stops at a range starting at or after `b`
      have hnot : ¬ uint.Z q.Lo' < uint.Z b := fun h => Hif (by rw [decide_eq_true h])
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      iframe
      ipureintro
      refine ⟨Hj.1, Hj.2.1, Hj.2.2, fun k q' hk hq' => ?_⟩
      have := hv.lo_mono hk Hq_lookup hq'
      have : uint.nat b ≤ uint.nat q.Lo' := by word
      omega
  · -- the loop stops at the end of `rs`
    iapply HΦ
    iframe
    ipureintro
    refine ⟨Hj.1, Hj.2.1, Hj.2.2, fun k q' hk hq' => ?_⟩
    simp [List.getElem?_eq_none (show rs.length ≤ k by omega)] at hq'

-- The rest of `trim` after `rs[i]`'s piece, with `mid` holding it, the same
-- from both outcomes of `first.Lo < a`.
set_option hygiene false in
local macro "trim_last" : tactic => `(tactic| (
  have hj1 : sint.Z (j - W64 1) = sint.Z j - 1 := by word
  have hc1 : 0 ≤ sint.Z (j - W64 1) := by omega
  have hc2 : sint.Z (j - W64 1) < sint.Z s.len := by omega
  have hj1n := snat_eq (x := j - W64 1) hc1
  simp only [hc1, hc2, _root_.and_self, ↓reduceIte]
  list_elem rs (sint.nat (j - W64 1)) as l
  wp_apply wp_load_slice_index s (sint.Z (j - W64 1)) rs dq l hc1 $$ [Hs] with Hs
  · iframe; ipureintro; exact Hl_lookup
  have hl : rs[sint.nat j - 1]? = some l := by
    rw [show sint.nat j - 1 = sint.nat (j - W64 1) by omega]; exact Hl_lookup
  try wp_auto
  wp_if_destruct
  · have hc : uint.nat b < uint.nat l.Hi' := by
      first
      | (have := of_decide_eq_true (go.intoVal_inj Hif); word)
      | word
    have hR : rpiece rs (sint.nat i) (sint.nat j) b = [⟨b, l.Hi'⟩] := by
      simp [rpiece, hijn, hl, hc]
    wp_apply wp_slice_literal (V := Range) [⟨b, l.Hi'⟩]
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append (V := Range) ml _ _ _ (DFrac.own 1) $$ [Hml Hcap Hsl]
      as %ml' ⟨Hml', -, -⟩
    · iframe
    try wp_auto
    iapply HΦ
    iframe
    rw [hR]
    iexact Hml'
  · have hc : ¬ uint.nat b < uint.nat l.Hi' := by
      first
      | (have : ¬ uint.Z b < uint.Z l.Hi' := fun h => Hif (by rw [decide_eq_true h]); word)
      | (intro h; apply Hif; word)
    have hR : rpiece rs (sint.nat i) (sint.nat j) b = [] := by
      simp [rpiece, hijn, hl, hc]
    try (simp only [show ¬ uint.Z b < uint.Z l.Hi' by word, decide_false, Bool.false_eq_true,
      ↓reduceIte]; wp_auto)
    iapply HΦ
    iframe
    rw [hR, List.append_nil]
    iexact Hml))

theorem wp_trim (s : GoSlice) (rs : List Range) (dq : DFrac) (i j : w64) (a b : w32)
    (hi : 0 ≤ sint.Z i) (hij : sint.Z i ≤ sint.Z j) (hj : sint.Z j ≤ sint.Z s.len) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (App (App (App (Val (@! trim)) (Val #s)) (Val #i)) (Val #j)) (Val #a)) (Val #b))
    {{ (m : GoSlice), RET #m; s ↦*{dq} rs ∗
        m ↦* (lpiece rs (sint.nat i) (sint.nat j) a ++ rpiece rs (sint.nat i) (sint.nat j) b) }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  have hin := snat_eq (x := i) hi
  have hjn := snat_eq (x := j) (by omega)
  wp_if_destruct
  · have hlt : sint.Z i < sint.Z j := by
      first
      | (guard_hyp Hif :ₐ sint.Z i < sint.Z j; exact Hif)
      | exact of_decide_eq_true (go.intoVal_inj Hif)
    have hijn : sint.nat i < sint.nat j := by omega
    have hb : sint.Z i < sint.Z s.len := by omega
    simp only [hi, hb, _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat i) as f
    wp_apply wp_load_slice_index s (sint.Z i) rs dq f hi $$ [Hs] with Hs
    · iframe; ipureintro; exact Hf_lookup
    try wp_auto
    wp_if_destruct
    · have hc : uint.nat f.Lo' < uint.nat a := by
        first
        | (have := of_decide_eq_true (go.intoVal_inj Hif); word)
        | word
      have hL : lpiece rs (sint.nat i) (sint.nat j) a = [⟨f.Lo', a⟩] := by
        simp [lpiece, hijn, Hf_lookup, hc]
      wp_apply wp_slice_literal (V := Range) [⟨f.Lo', a⟩]
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_apply wp_slice_append (V := Range) slice.nil [] _ _ (DFrac.own 1) $$ [Hsl]
        as %ml ⟨Hml, Hcap, -⟩
      · isplitl []
        · iapply ownSlice_nil
        isplitl []
        · iapply ownSliceCap_nil
        iexact Hsl
      rw [List.nil_append, ← hL]
      try wp_auto
      trim_last
    · have hc : ¬ uint.nat f.Lo' < uint.nat a := by
        first
        | (have : ¬ uint.Z f.Lo' < uint.Z a := fun h => Hif (by rw [decide_eq_true h]); word)
        | (intro h; apply Hif; word)
      have hL : lpiece rs (sint.nat i) (sint.nat j) a = [] := by
        simp [lpiece, hijn, Hf_lookup, hc]
      try (simp only [show ¬ uint.Z f.Lo' < uint.Z a by word, decide_false, Bool.false_eq_true,
        ↓reduceIte]; wp_auto)
      have hz : (zero_val GoSlice) = slice.nil := rfl
      generalize hml : (zero_val GoSlice) = ml
      ihave Hml : (ml ↦* lpiece rs (sint.nat i) (sint.nat j) a : IProp GF) $$ []
      · rw [← hml, hz, hL]; iapply ownSlice_nil
      ihave Hcap : ownSliceCap (GF := GF) Range ml (DFrac.own 1) $$ []
      · rw [← hml, hz]; iapply ownSliceCap_nil
      trim_last
  · have hge : ¬ sint.Z i < sint.Z j := by
      first
      | (guard_hyp Hif :ₐ ¬ sint.Z i < sint.Z j; exact Hif)
      | exact fun h => Hif (by rw [decide_eq_true h])
    have hijn : ¬ sint.nat i < sint.nat j := by omega
    try (simp only [hge, decide_false, ↓reduceIte, _root_.decide_true]; wp_auto)
    iapply HΦ
    iframe
    rw [show lpiece rs (sint.nat i) (sint.nat j) a ++ rpiece rs (sint.nat i) (sint.nat j) b = [] by
      simp [lpiece, rpiece, hijn]]
    iapply ownSlice_nil

theorem wp_RemoveRange (s : GoSlice) (rs : List Range) (dq : DFrac) (a b : w32) (hv : Valid rs)
    (hab : uint.nat a < uint.nat b) (hmax : sint.Z s.len < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ s ↦*{dq} rs }}
      (App (App (App (Val (@! RemoveRange)) (Val #s)) (Val #a)) (Val #b))
    {{ (res : GoSlice), RET #res; s ↦*{dq} rs ∗ ∃ rs' : List Range, res ↦* rs' ∗
        ⌜Valid rs' ∧ ∀ y, Mem rs' y ↔ Mem rs y ∧ ¬ (uint.nat a ≤ y ∧ y < uint.nat b)⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen' := snat_eq (x := s.len) Hlen.2
  wp_apply wp_firstEndingAtOrAfter s rs dq a hv $$ [$Hs] as %i0 ⟨Hs, %Hi⟩
  have hi0n := snat_eq (x := i0) Hi.1
  wp_apply wp_firstStartingFrom s rs dq i0 b hv Hi.1 (by omega) $$ [$Hs] as %j0 ⟨Hs, %Hj⟩
  have hj0n := snat_eq (x := j0) (by omega)
  wp_apply wp_trim s rs dq i0 j0 a b Hi.1 Hj.1 Hj.2.1 $$ [$Hs] as %m ⟨Hs, Hm⟩
  wp_apply wp_splice s rs dq m _ (DFrac.own 1) i0 j0 Hi.1 Hj.1 Hj.2.1 hmax
    (by have := lpiece_length rs (sint.nat i0) (sint.nat j0) a
        have := rpiece_length rs (sint.nat i0) (sint.nat j0) b
        simp only [List.length_append]; omega) $$ [$Hs $Hm] as %res ⟨Hs, Hm, Hres⟩
  iapply HΦ
  iframe
  ipureintro
  have := remove_correct hv hab (i := sint.nat i0) (j := sint.nat j0) (by omega) (by omega)
    Hi.2.2.1 Hi.2.2.2 Hj.2.2.1 Hj.2.2.2
  simpa only [List.append_assoc] using this

end wps
end github_com.nikicat.formal_verification_eval.go.intervalset
end Perennial
