import Aeneas
import Playground.Funs
open Aeneas Aeneas.Std Result ControlFlow

namespace playground

/-! # `IntervalSet`

A set of `u32` values stored as a `Vec` of half-open ranges `[lo, hi)`.

Invariant (`Valid`): every range is non-empty, and each ends before the
next one starts, so the ranges are sorted and neither overlap nor touch.

Specs: `contains x` returns whether `x` is in one of the ranges, and
`insert_range a b` keeps the invariant and adds exactly `[a, b)`.
-/

open interval_set

instance : Inhabited Range := ⟨⟨0#u32, 0#u32⟩⟩

/-- The invariant. -/
def Valid (l : List Range) : Prop :=
  (∀ i, i < l.length → l[i]!.lo.val < l[i]!.hi.val) ∧
  (∀ i, i + 1 < l.length → l[i]!.hi.val < l[i + 1]!.lo.val)

/-- `x` is in one of the ranges `l[i]`, `i ≤ k < j`. -/
def MemBetween (l : List Range) (i j : Nat) (x : Nat) : Prop :=
  ∃ k, i ≤ k ∧ k < j ∧ k < l.length ∧ l[k]!.lo.val ≤ x ∧ x < l[k]!.hi.val

/-- `x` is in the set. -/
def Mem (l : List Range) (x : Nat) : Prop := MemBetween l 0 l.length x

/-- In a valid list, every range ends before any later one starts. -/
theorem Valid.hi_lt_lo {l : List Range} (h : Valid l) :
    ∀ i j, i < j → j < l.length → l[i]!.hi.val < l[j]!.lo.val := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have h2 := h.2 j (by omega)
    by_cases hji : i = j
    · subst hji; exact h2
    · have := ih (by omega) (by omega)
      have := h.1 j (by omega)
      omega

/-- The index of the first range that ends at or after `x`. -/
def IsFirstEnding (l : List Range) (x : Nat) (r : Nat) : Prop :=
  r ≤ l.length ∧
  (∀ i, i < r → l[i]!.hi.val < x) ∧
  (∀ i, r ≤ i → i < l.length → x ≤ l[i]!.hi.val)

def first_ending_inv (l : List Range) (x : Nat) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ l.length ∧
  (∀ i, i < lo → l[i]!.hi.val < x) ∧
  (∀ i, hi ≤ i → i < l.length → x ≤ l[i]!.hi.val)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem IntervalSet.first_ending_at_or_after_loop.spec (v : alloc.vec.Vec Range) (x : U32)
    (hv : Valid v.val) (lo hi : Usize) (h : first_ending_inv v.val x.val lo.val hi.val) :
    IntervalSet.first_ending_at_or_after_loop v x lo hi ⦃ r => IsFirstEnding v.val x.val r.val ⦄ := by
  unfold IntervalSet.first_ending_at_or_after_loop
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val)
    (fun p => first_ending_inv v.val x.val p.1.val p.2.val) _ _ _ ?_ h
  clear h
  rintro ⟨lo, hi⟩ hinv
  simp only [first_ending_inv] at hinv
  unfold IntervalSet.first_ending_at_or_after_loop.body
  step*
  all_goals
    simp only [first_ending_inv, IsFirstEnding, ← getElem!_pos] at *
    split_conjs
  all_goals first
    | scalar_tac
    | grind
    | (intro i hi
       have hm : mid.val < v.val.length := by scalar_tac
       have hx : r.hi.val < x.val := by scalar_tac
       have h1 := hv.1 mid.val hm
       subst r_post
       by_cases hi' : i = mid.val
       · subst hi'; exact hx
       · have := hv.hi_lt_lo i mid.val (by scalar_tac) hm; omega)
    | (intro i hi hi2; have := hv.hi_lt_lo mid.val i; have := hv.1 i; grind)
    | fail "first_ending_at_or_after: no proof for this part"

theorem IntervalSet.first_ending_at_or_after.spec (self : IntervalSet) (x : U32)
    (hv : Valid self.ranges.val) :
    IntervalSet.first_ending_at_or_after self x ⦃ r => IsFirstEnding self.ranges.val x.val r.val ⦄ := by
  unfold IntervalSet.first_ending_at_or_after
  apply IntervalSet.first_ending_at_or_after_loop.spec _ _ hv
  refine ⟨by simp, by scalar_tac, by simp, ?_⟩
  intro i h1 h2; scalar_tac

/-- Only the first range that ends at or after `x` can contain `x`. -/
theorem Valid.mem_iff {l : List Range} {x i : Nat} (hv : Valid l) (hi : IsFirstEnding l x i) :
    Mem l x ↔ i < l.length ∧ l[i]!.lo.val ≤ x ∧ x < l[i]!.hi.val := by
  obtain ⟨hle, hlt, hge⟩ := hi
  constructor
  · rintro ⟨k, -, hk, -, hlo, hhi⟩
    rcases Nat.lt_trichotomy k i with h | rfl | h
    · have := hlt k h; omega
    · exact ⟨hk, hlo, hhi⟩
    · have := hv.hi_lt_lo i k h hk
      have := hge i (by omega) (by omega)
      omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨i, by omega, h1, h1, h2, h3⟩

theorem IntervalSet.contains.spec (self : IntervalSet) (x : U32) (hv : Valid self.ranges.val) :
    IntervalSet.contains self x ⦃ b => (b = true ↔ Mem self.ranges.val x.val) ⦄ := by
  unfold IntervalSet.contains
  step with IntervalSet.first_ending_at_or_after.spec as ⟨ i, hi ⟩
  rw [hv.mem_iff hi]
  step*
  all_goals simp only [← getElem!_pos] at *
  all_goals subst_vars
  all_goals simp_all

/-! ## `insert_range` -/

/-- Invariant of the merge loop: `[lo, hi)` is exactly `[a, b)` together with
the ranges `l[i..j]`. -/
def merge_inv (l : List Range) (i : Nat) (a b : Nat) (lo hi j : Nat) : Prop :=
  i ≤ j ∧ j ≤ l.length ∧ lo ≤ a ∧ a < b ∧ b ≤ hi ∧
  (lo = a ∨ (i < j ∧ i < l.length ∧ lo = l[i]!.lo.val)) ∧
  (hi = b ∨ ∃ k, i ≤ k ∧ k < j ∧ k < l.length ∧ hi = l[k]!.hi.val) ∧
  (∀ x, (lo ≤ x ∧ x < hi) ↔ (a ≤ x ∧ x < b) ∨ MemBetween l i j x)

theorem MemBetween.step {l : List Range} {i j x : Nat} (hj : j < l.length) (hij : i ≤ j) :
    MemBetween l i (j + 1) x ↔ MemBetween l i j x ∨ (l[j]!.lo.val ≤ x ∧ x < l[j]!.hi.val) := by
  constructor
  · rintro ⟨k, h1, h2, h3, h4, h5⟩
    by_cases hk : k = j
    · subst hk; exact Or.inr ⟨h4, h5⟩
    · exact Or.inl ⟨k, h1, by omega, h3, h4, h5⟩
  · rintro (⟨k, h1, h2, h3, h4, h5⟩ | ⟨h4, h5⟩)
    · exact ⟨k, h1, by omega, h3, h4, h5⟩
    · exact ⟨j, hij, by omega, hj, h4, h5⟩

theorem merge_inv.step {l : List Range} {i a b lo hi j : Nat} (hv : Valid l)
    (hge : ∀ k, i ≤ k → k < l.length → a ≤ l[k]!.hi.val)
    (h : merge_inv l i a b lo hi j) (hj : j < l.length) (hb : l[j]!.lo.val ≤ b) :
    merge_inv l i a b (min lo l[j]!.lo.val) (max hi l[j]!.hi.val) (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, hlo, hhi, hmem⟩ := h
  have hj1 := hv.1 j hj
  have hja := hge j h1 hj
  refine ⟨by omega, by omega, by omega, h4, by omega, ?_, ?_, ?_⟩
  · by_cases hm : lo ≤ l[j]!.lo.val
    · rw [Nat.min_eq_left hm]
      rcases hlo with hlo | ⟨hl1, hl2, hl3⟩
      · exact Or.inl hlo
      · exact Or.inr ⟨by omega, hl2, hl3⟩
    · rw [Nat.min_eq_right (by omega)]
      by_cases hij : i = j
      · subst hij; exact Or.inr ⟨by omega, hj, rfl⟩
      · -- A later range starts after the end of range i, and so after a.
        exfalso
        have := hv.hi_lt_lo i j (by omega) hj
        have := hge i (le_refl _) (by omega)
        have := hv.1 i (by omega)
        rcases hlo with hlo | ⟨-, -, hlo⟩ <;> omega
  · by_cases hm : l[j]!.hi.val ≤ hi
    · rw [Nat.max_eq_left hm]
      rcases hhi with hhi | ⟨k, hk1, hk2, hk3, hk4⟩
      · exact Or.inl hhi
      · exact Or.inr ⟨k, hk1, by omega, hk3, hk4⟩
    · rw [Nat.max_eq_right (by omega)]
      exact Or.inr ⟨j, h1, by omega, hj, rfl⟩
  · intro x
    rw [MemBetween.step hj h1]
    have hx := hmem x
    have e1 : min lo l[j]!.lo.val = lo ∨ min lo l[j]!.lo.val = l[j]!.lo.val := by omega
    have e2 : max hi l[j]!.hi.val = hi ∨ max hi l[j]!.hi.val = l[j]!.hi.val := by omega
    have e3 : min lo l[j]!.lo.val ≤ lo ∧ min lo l[j]!.lo.val ≤ l[j]!.lo.val := by omega
    have e4 : hi ≤ max hi l[j]!.hi.val ∧ l[j]!.hi.val ≤ max hi l[j]!.hi.val := by omega
    generalize min lo l[j]!.lo.val = lo' at *
    generalize max hi l[j]!.hi.val = hi' at *
    by_cases hm : MemBetween l i j x <;>
      simp only [hm, or_true, true_or, or_false, false_or, iff_true] at hx ⊢ <;> omega

/-- When the merge loop stops, the merged range lies strictly between the
ranges before `i` and the ranges from `j` on. -/
theorem merge_inv.gaps {l : List Range} {i a b lo hi j : Nat} (hv : Valid l)
    (hbefore : i > 0 → l[i - 1]!.hi.val < a)
    (h : merge_inv l i a b lo hi j) (hstop : j < l.length → b < l[j]!.lo.val) :
    (i > 0 → l[i - 1]!.hi.val < lo) ∧ (j < l.length → hi < l[j]!.lo.val) := by
  obtain ⟨h1, h2, h3, h4, h5, hlo, hhi, -⟩ := h
  constructor
  · intro hi0
    rcases hlo with hlo | ⟨-, hl2, hl3⟩
    · have := hbefore hi0; omega
    · have := hv.hi_lt_lo (i - 1) i (by omega) hl2; omega
  · intro hj
    rcases hhi with hhi | ⟨k, hk1, hk2, hk3, hk4⟩
    · have := hstop hj; omega
    · have := hv.hi_lt_lo k j hk2 hj; omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySimpa false in
theorem IntervalSet.insert_range_loop0.spec (self : IntervalSet) (a b lo hi : U32) (i j : Usize)
    (hv : Valid self.ranges.val)
    (hge : ∀ k, i.val ≤ k → k < self.ranges.val.length → a.val ≤ self.ranges.val[k]!.hi.val)
    (h : merge_inv self.ranges.val i.val a.val b.val lo.val hi.val j.val) :
    IntervalSet.insert_range_loop0 self b lo hi j ⦃ r =>
      r.1 = self.ranges ∧ merge_inv self.ranges.val i.val a.val b.val r.2.1.val r.2.2.1.val r.2.2.2.val ∧
      (r.2.2.2.val < self.ranges.val.length → b.val < self.ranges.val[r.2.2.2.val]!.lo.val) ⦄ := by
  unfold IntervalSet.insert_range_loop0
  apply loop.spec_decr_nat (fun p => self.ranges.val.length - p.2.2.val)
    (fun p => merge_inv self.ranges.val i.val a.val b.val p.1.val p.2.1.val p.2.2.val) _ _ _ ?_ h
  clear h
  rintro ⟨lo, hi, j⟩ hinv
  simp only at hinv
  unfold IntervalSet.insert_range_loop0.body
  step*
  all_goals try (split_ifs <;> step*)
  all_goals simp only [← getElem!_pos] at *
  all_goals subst_vars
  -- Continue: the invariant holds for the merged range, and j grew.
  all_goals first
    | (refine ⟨?_, by scalar_tac⟩
       have hst := merge_inv.step hv hge hinv (by scalar_tac) (by scalar_tac)
       first
         | (rw [Nat.min_eq_right (by scalar_tac)] at hst)
         | (rw [Nat.min_eq_left (by scalar_tac)] at hst)
       first
         | (rw [Nat.max_eq_right (by scalar_tac)] at hst)
         | (rw [Nat.max_eq_left (by scalar_tac)] at hst)
       simpa [*] using hst)
    -- Exit: the next range starts after b, or there is none.
    | exact ⟨hinv, fun _ => by scalar_tac⟩
    | exact ⟨hinv, fun h => absurd h (by scalar_tac)⟩
    | fail "insert_range merge loop: no proof for this part"

/-- The first copy loop copies `v[0..i]`. -/
theorem IntervalSet.insert_range_loop1.spec (v : alloc.vec.Vec Range) (i : Usize)
    (out : alloc.vec.Vec Range) (k : Usize)
    (hi : i.val ≤ v.val.length) (hk : k.val ≤ i.val) (hout : out.val = v.val.take k.val) :
    IntervalSet.insert_range_loop1 v i out k ⦃ r => r.val = v.val.take i.val ⦄ := by
  unfold IntervalSet.insert_range_loop1
  apply loop.spec_decr_nat (fun p => i.val - p.2.val)
    (fun p => p.2.val ≤ i.val ∧ p.1.val = v.val.take p.2.val) _ _ _ ?_ ⟨hk, hout⟩
  rintro ⟨out, k⟩ ⟨hk, hout⟩
  simp only at hk hout
  unfold IntervalSet.insert_range_loop1.body
  step*
  · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    simp only [out1_post, hout, k1_post, r_post]
    rw [List.take_add_one]
    simp [List.getElem?_eq_getElem (show k.val < v.val.length by scalar_tac)]

/-- The second copy loop appends `v[j..]`. -/
theorem IntervalSet.insert_range_loop2.spec (v : alloc.vec.Vec Range)
    (out : alloc.vec.Vec Range) (pre : List Range) (j k : Usize)
    (hjk : j.val ≤ k.val) (hk : k.val ≤ v.val.length)
    (hroom : pre.length + (v.val.length - j.val) ≤ Usize.max)
    (hout : out.val = pre ++ (v.val.drop j.val).take (k.val - j.val)) :
    IntervalSet.insert_range_loop2 v out k ⦃ r => r.val = pre ++ v.val.drop j.val ⦄ := by
  unfold IntervalSet.insert_range_loop2
  apply loop.spec_decr_nat (fun p => v.val.length - p.2.val)
    (fun p => j.val ≤ p.2.val ∧ p.2.val ≤ v.val.length ∧
      p.1.val = pre ++ (v.val.drop j.val).take (p.2.val - j.val)) _ _ _ ?_ ⟨hjk, hk, hout⟩
  rintro ⟨out, k⟩ ⟨hjk, hk, hout⟩
  simp only at hjk hk hout
  unfold IntervalSet.insert_range_loop2.body
  step*
  · -- `push` needs room for one more range.
    rw [hout]; simp; scalar_tac
  · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    simp only [out1_post, hout, k1_post, r_post]
    rw [show k.val + 1 - j.val = (k.val - j.val) + 1 by scalar_tac, List.take_add_one]
    simp [List.getElem?_drop, show j.val + (k.val - j.val) = k.val by scalar_tac,
      List.getElem?_eq_getElem (show k.val < v.val.length by scalar_tac)]
  · have hk' : k.val = v.val.length := by scalar_tac
    rw [hout, hk', List.take_of_length_le (by simp)]

/-! ### The new list -/

theorem getElem!_splice (l : List Range) (i j : Nat) (r : Range) (p : Nat)
    (hi : i ≤ j) (_hj : j ≤ l.length) :
    (l.take i ++ r :: l.drop j)[p]! =
      if p < i then l[p]! else if p = i then r else l[p - i - 1 + j]! := by
  have hti : (l.take i).length = i := by simp; omega
  simp only [getElem!_def]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · subst h2; rw [List.getElem?_append_right (by omega)]; simp [hti]
  · rw [List.getElem?_append_right (by omega), hti, List.getElem?_cons]
    simp only [show ¬ p - i = 0 by omega, ↓reduceIte, List.getElem?_drop]
    congr 2; omega

theorem length_splice (l : List Range) (i j : Nat) (r : Range) (hi : i ≤ j) (hj : j ≤ l.length) :
    (l.take i ++ r :: l.drop j).length = i + 1 + (l.length - j) := by
  simp; omega

/-- Replacing `l[i..j]` by `r` keeps the list valid, when `r` is non-empty
and fits between `l[i - 1]` and `l[j]`. -/
theorem Valid.splice {l : List Range} {i j : Nat} {r : Range} (hv : Valid l)
    (hi : i ≤ j) (hj : j ≤ l.length) (hr : r.lo.val < r.hi.val)
    (hbefore : i > 0 → l[i - 1]!.hi.val < r.lo.val)
    (hafter : j < l.length → r.hi.val < l[j]!.lo.val) :
    Valid (l.take i ++ r :: l.drop j) := by
  rw [Valid, length_splice _ _ _ _ hi hj]
  constructor
  · intro p hp
    rw [getElem!_splice _ _ _ _ _ hi hj]
    split_ifs
    · exact hv.1 p (by omega)
    · exact hr
    · exact hv.1 _ (by omega)
  · intro p hp
    rw [getElem!_splice _ _ _ _ _ hi hj, getElem!_splice _ _ _ _ _ hi hj]
    by_cases c1 : p + 1 < i
    · simp only [c1, show p < i by omega, ↓reduceIte]; exact hv.2 p (by omega)
    by_cases c2 : p + 1 = i
    · simp only [c2, show p < i by omega, ↓reduceIte, lt_irrefl]
      have := hbefore (by omega); rwa [show i - 1 = p by omega] at this
    by_cases c3 : p = i
    · simp only [c3, lt_irrefl, ↓reduceIte, show i + 1 ≠ i by omega, show ¬ i + 1 < i by omega]
      rw [show i + 1 - i - 1 + j = j by omega]; exact hafter (by omega)
    · simp only [c1, c2, c3, show ¬ p < i by omega, ↓reduceIte]
      have := hv.2 (p - i - 1 + j) (by omega)
      rwa [show p - i - 1 + j + 1 = p + 1 - i - 1 + j by omega] at this

/-- … and adds exactly what `r` adds beyond `l[i..j]`. -/
theorem Mem.splice {l : List Range} {i j : Nat} {r : Range} (x : Nat)
    (hi : i ≤ j) (hj : j ≤ l.length) :
    Mem (l.take i ++ r :: l.drop j) x ↔
      MemBetween l 0 i x ∨ (r.lo.val ≤ x ∧ x < r.hi.val) ∨ MemBetween l j l.length x := by
  simp only [Mem, MemBetween, length_splice _ _ _ _ hi hj]
  constructor
  · rintro ⟨p, -, hp, -, h1, h2⟩
    rw [getElem!_splice _ _ _ _ _ hi hj] at h1 h2
    split_ifs at h1 h2 with c1 c2
    · exact Or.inl ⟨p, by omega, c1, by omega, h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨p - i - 1 + j, by omega, by omega, by omega, h1, h2⟩)
  · rintro (⟨p, -, hp, -, h1, h2⟩ | ⟨h1, h2⟩ | ⟨p, hp1, hp2, -, h1, h2⟩)
    · refine ⟨p, by omega, by omega, by omega, ?_⟩
      simp only [getElem!_splice _ _ _ _ _ hi hj, hp, ↓reduceIte]; exact ⟨h1, h2⟩
    · refine ⟨i, by omega, by omega, by omega, ?_⟩
      simp only [getElem!_splice _ _ _ _ _ hi hj, lt_irrefl, ↓reduceIte]; exact ⟨h1, h2⟩
    · refine ⟨p - j + i + 1, by omega, by omega, by omega, ?_⟩
      simp only [getElem!_splice _ _ _ _ _ hi hj, show ¬ p - j + i + 1 < i by omega,
        show p - j + i + 1 ≠ i by omega, ↓reduceIte, show p - j + i + 1 - i - 1 + j = p by omega]
      exact ⟨h1, h2⟩

/-- `Mem` splits at `i ≤ j` into before `i`, `[i, j)` and from `j` on. -/
theorem Mem.split {l : List Range} {i j : Nat} (x : Nat) :
    Mem l x ↔ MemBetween l 0 i x ∨ MemBetween l i j x ∨ MemBetween l j l.length x := by
  simp only [Mem, MemBetween]
  constructor
  · rintro ⟨k, -, hk, hk2, h1, h2⟩
    by_cases c1 : k < i
    · exact Or.inl ⟨k, by omega, c1, hk2, h1, h2⟩
    by_cases c2 : k < j
    · exact Or.inr (Or.inl ⟨k, by omega, c2, hk2, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨k, by omega, hk, hk2, h1, h2⟩)
  · rintro (⟨k, _, _, hk2, h1, h2⟩ | ⟨k, _, _, hk2, h1, h2⟩ | ⟨k, _, _, hk2, h1, h2⟩) <;>
      exact ⟨k, by omega, hk2, hk2, h1, h2⟩

/-! ### The spec -/

/-- `insert_range a b` keeps the invariant and adds exactly the values of
`[a, b)`. It needs room for one more range. -/
theorem IntervalSet.insert_range.spec (self : IntervalSet) (a b : U32)
    (hv : Valid self.ranges.val) (hroom : self.ranges.val.length < Usize.max) :
    IntervalSet.insert_range self a b ⦃ s =>
      Valid s.ranges.val ∧
      ∀ x, Mem s.ranges.val x ↔ Mem self.ranges.val x ∨ (a.val ≤ x ∧ x < b.val) ⦄ := by
  unfold IntervalSet.insert_range
  split
  · -- An empty range adds nothing.
    simp only [WP.spec_ok]
    refine ⟨hv, fun x => ?_⟩
    have : ¬ (a.val ≤ x ∧ x < b.val) := by scalar_tac
    simp [this]
  rename_i hab
  have hab : a.val < b.val := by scalar_tac
  step with IntervalSet.first_ending_at_or_after.spec as ⟨ i, hfirst ⟩
  obtain ⟨hil, hlt, hge⟩ := hfirst
  have hbefore : i.val > 0 → self.ranges.val[i.val - 1]!.hi.val < a.val :=
    fun h => hlt _ (by omega)
  step with IntervalSet.insert_range_loop0.spec self a b a b i i hv hge as
    ⟨ v, lo, hi, j, hv0, hmerge, hstop ⟩
  · -- On entry, [lo, hi) = [a, b) and no range has been merged yet.
    refine ⟨le_refl _, hil, le_refl _, hab, le_refl _, Or.inl rfl, Or.inl rfl, fun x => ?_⟩
    simp only [MemBetween]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨k, h1, h2, -⟩)
      · exact h
      · omega
  subst hv0
  have hgaps := hmerge.gaps hv hbefore hstop
  obtain ⟨hij, hjl, hlo, -, hhi, -, -, hmem⟩ := hmerge
  step with IntervalSet.insert_range_loop1.spec as ⟨ out, hout ⟩
  · simp
  -- `push` of the merged range: room comes from `hroom`.
  step*
  step with IntervalSet.insert_range_loop2.spec self.ranges out1
    (self.ranges.val.take i.val ++ [Range.mk lo hi]) j j as ⟨ out2, hout2 ⟩
  -- Its preconditions: room for v[j..], and out1 = v[..i] ++ [merged].
  · simp [out1_post, hout]
  simp only [List.append_assoc, List.singleton_append] at hout2
  rw [hout2]
  refine ⟨hv.splice hij hjl (by scalar_tac) hgaps.1 hgaps.2, fun x => ?_⟩
  rw [Mem.splice x hij hjl, Mem.split x, hmem x]
  -- Before i, [a, b) or the merged ranges, from j on: the same on both sides.
  constructor
  · rintro (h | (h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))

end playground
