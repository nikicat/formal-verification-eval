import Aeneas
import Playground.Funs
open Aeneas Aeneas.Std Result ControlFlow

namespace playground

/-! # `IntervalSet`

A set of values of a totally ordered type `T`, stored as a `Vec` of
half-open ranges `[lo, hi)`.

Invariant (`Valid`): every range is non-empty, and each ends before the
next one starts, so the ranges are sorted and neither overlap nor touch.

Specs: `contains x` returns whether `x` is in one of the ranges, and
`insert_range a b` keeps the invariant and adds exactly `[a, b)`.

The Rust code is generic over `T: Ord + Copy`; Aeneas passes the `Ord`
instance as an argument. The specs hold for any `T` with a linear order
(`LinearOrder T`) that the instance's comparisons compute (`LawfulOrd`).
Index arithmetic is on `Nat` (`omega`, `scalar_tac`); facts about values
are closed by Mathlib's `order` tactic.
-/

open interval_set

variable {T : Type} [LinearOrder T] [Inhabited T]

/-- The Rust `Ord` instance computes `T`'s order. -/
structure LawfulOrd (ord : core.cmp.Ord T) : Prop where
  lt : ∀ a b : T, ord.partialOrdInst.lt a b = ok (decide (a < b))
  le : ∀ a b : T, ord.partialOrdInst.le a b = ok (decide (a ≤ b))
  gt : ∀ a b : T, ord.partialOrdInst.gt a b = ok (decide (b < a))
  ge : ∀ a b : T, ord.partialOrdInst.ge a b = ok (decide (b ≤ a))

instance : Inhabited (Range T) := ⟨⟨default, default⟩⟩

/-- The invariant. -/
def Valid (l : List (Range T)) : Prop :=
  (∀ i, i < l.length → l[i]!.lo < l[i]!.hi) ∧
  (∀ i, i + 1 < l.length → l[i]!.hi < l[i + 1]!.lo)

/-- `x` is in one of the ranges `l[i]`, `i ≤ k < j`. -/
def MemBetween (l : List (Range T)) (i j : Nat) (x : T) : Prop :=
  ∃ k, i ≤ k ∧ k < j ∧ k < l.length ∧ l[k]!.lo ≤ x ∧ x < l[k]!.hi

/-- `x` is in the set. -/
def Mem (l : List (Range T)) (x : T) : Prop := MemBetween l 0 l.length x

/-- In a valid list, every range ends before any later one starts. -/
theorem Valid.hi_lt_lo {l : List (Range T)} (h : Valid l) :
    ∀ i j, i < j → j < l.length → l[i]!.hi < l[j]!.lo := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have h2 := h.2 j (by omega)
    by_cases hji : i = j
    · subst hji; exact h2
    · have := ih (by omega) (by omega)
      have := h.1 j (by omega)
      order

/-- The index of the first range that ends at or after `x`. -/
def IsFirstEnding (l : List (Range T)) (x : T) (r : Nat) : Prop :=
  r ≤ l.length ∧
  (∀ i, i < r → l[i]!.hi < x) ∧
  (∀ i, r ≤ i → i < l.length → x ≤ l[i]!.hi)

def first_ending_inv (l : List (Range T)) (x : T) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ l.length ∧
  (∀ i, i < lo → l[i]!.hi < x) ∧
  (∀ i, hi ≤ i → i < l.length → x ≤ l[i]!.hi)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem IntervalSet.first_ending_at_or_after_loop.spec (ord : core.cmp.Ord T)
    (cp : core.marker.Copy T) (ho : LawfulOrd ord) (v : alloc.vec.Vec (Range T)) (x : T)
    (hv : Valid v.val) (lo hi : Usize) (h : first_ending_inv v.val x lo.val hi.val) :
    IntervalSet.first_ending_at_or_after_loop ord cp v x lo hi
      ⦃ r => IsFirstEnding v.val x r.val ⦄ := by
  unfold IntervalSet.first_ending_at_or_after_loop
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val)
    (fun p => first_ending_inv v.val x p.1.val p.2.val) _ _ _ ?_ h
  clear h
  rintro ⟨lo, hi⟩ ⟨hlohi, hhil, hbelow, habove⟩
  simp only at hlohi hhil hbelow habove
  unfold IntervalSet.first_ending_at_or_after_loop.body
  simp only [ho.lt]
  step*
  all_goals
    simp only [first_ending_inv, IsFirstEnding, ← getElem!_pos, decide_eq_true_eq] at *
    split_conjs
  all_goals subst_vars
  all_goals first
    | scalar_tac
    | (intro i hi
       have hm : mid.val < v.val.length := by scalar_tac
       have h1 := hv.1 mid.val hm
       by_cases hi' : i = mid.val
       · subst hi'; assumption
       · have := hv.hi_lt_lo i mid.val (by scalar_tac) hm; order)
    | (intro i hi hi2
       have hm : mid.val < v.val.length := by scalar_tac
       by_cases hi' : i = mid.val
       · subst hi'; order
       · have := hv.hi_lt_lo mid.val i (by scalar_tac) hi2
         have := hv.1 i hi2
         have := hv.1 mid.val hm
         order)
    | (intro i h1 h2; exact habove i (by scalar_tac) h2)
    | (intro i h1; exact hbelow i (by scalar_tac))
    | fail "first_ending_at_or_after: no proof for this part"

theorem IntervalSet.first_ending_at_or_after.spec (ord : core.cmp.Ord T)
    (cp : core.marker.Copy T) (ho : LawfulOrd ord) (self : IntervalSet T) (x : T)
    (hv : Valid self.ranges.val) :
    IntervalSet.first_ending_at_or_after ord cp self x
      ⦃ r => IsFirstEnding self.ranges.val x r.val ⦄ := by
  unfold IntervalSet.first_ending_at_or_after
  apply IntervalSet.first_ending_at_or_after_loop.spec _ _ ho _ _ hv
  refine ⟨by simp, by scalar_tac, by simp, ?_⟩
  intro i h1 h2; scalar_tac

/-- Only the first range that ends at or after `x` can contain `x`. -/
theorem Valid.mem_iff {l : List (Range T)} {x : T} {i : Nat} (hv : Valid l)
    (hi : IsFirstEnding l x i) :
    Mem l x ↔ i < l.length ∧ l[i]!.lo ≤ x ∧ x < l[i]!.hi := by
  obtain ⟨hle, hlt, hge⟩ := hi
  constructor
  · rintro ⟨k, -, hk, -, hlo, hhi⟩
    rcases Nat.lt_trichotomy k i with h | rfl | h
    · have := hlt k h; order
    · exact ⟨hk, hlo, hhi⟩
    · have := hv.hi_lt_lo i k h hk
      have := hge i (by omega) (by omega)
      order
  · rintro ⟨h1, h2, h3⟩
    exact ⟨i, by omega, h1, h1, h2, h3⟩

theorem IntervalSet.contains.spec (ord : core.cmp.Ord T) (cp : core.marker.Copy T)
    (ho : LawfulOrd ord) (self : IntervalSet T) (x : T) (hv : Valid self.ranges.val) :
    IntervalSet.contains ord cp self x ⦃ b => (b = true ↔ Mem self.ranges.val x) ⦄ := by
  unfold IntervalSet.contains
  step with IntervalSet.first_ending_at_or_after.spec ord cp ho as ⟨ i, hi ⟩
  rw [hv.mem_iff hi]
  simp only [ho.lt, ho.le]
  step*
  all_goals simp only [← getElem!_pos] at *
  all_goals subst_vars
  all_goals simp_all

/-! ## `insert_range` -/

/-- Invariant of the merge loop: `[lo, hi)` is exactly `[a, b)` together with
the ranges `l[i..j]`. -/
def merge_inv (l : List (Range T)) (i : Nat) (a b : T) (lo hi : T) (j : Nat) : Prop :=
  i ≤ j ∧ j ≤ l.length ∧ lo ≤ a ∧ a < b ∧ b ≤ hi ∧
  (lo = a ∨ (i < j ∧ i < l.length ∧ lo = l[i]!.lo)) ∧
  (hi = b ∨ ∃ k, i ≤ k ∧ k < j ∧ k < l.length ∧ hi = l[k]!.hi) ∧
  (∀ x, (lo ≤ x ∧ x < hi) ↔ (a ≤ x ∧ x < b) ∨ MemBetween l i j x)

theorem MemBetween.step {l : List (Range T)} {i j : Nat} {x : T} (hj : j < l.length)
    (hij : i ≤ j) :
    MemBetween l i (j + 1) x ↔ MemBetween l i j x ∨ (l[j]!.lo ≤ x ∧ x < l[j]!.hi) := by
  constructor
  · rintro ⟨k, h1, h2, h3, h4, h5⟩
    by_cases hk : k = j
    · subst hk; exact Or.inr ⟨h4, h5⟩
    · exact Or.inl ⟨k, h1, by omega, h3, h4, h5⟩
  · rintro (⟨k, h1, h2, h3, h4, h5⟩ | ⟨h4, h5⟩)
    · exact ⟨k, h1, by omega, h3, h4, h5⟩
    · exact ⟨j, hij, by omega, hj, h4, h5⟩

/-- One merge step: range `j` overlaps or touches `[lo, hi)`, and the new
bounds are `min lo l[j].lo` and `max hi l[j].hi`. -/
theorem merge_inv.step {l : List (Range T)} {i : Nat} {a b lo hi : T} {j : Nat} (hv : Valid l)
    (hge : ∀ k, i ≤ k → k < l.length → a ≤ l[k]!.hi)
    (h : merge_inv l i a b lo hi j) (hj : j < l.length) (hb : l[j]!.lo ≤ b) :
    merge_inv l i a b (min lo l[j]!.lo) (max hi l[j]!.hi) (j + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, hlo, hhi, hmem⟩ := h
  have hj1 := hv.1 j hj
  have hja := hge j h1 hj
  refine ⟨by omega, by omega, by order, h4, by order, ?_, ?_, ?_⟩
  · by_cases hm : lo ≤ l[j]!.lo
    · rw [min_eq_left hm]
      rcases hlo with hlo | ⟨hl1, hl2, hl3⟩
      · exact Or.inl hlo
      · exact Or.inr ⟨by omega, hl2, hl3⟩
    · rw [min_eq_right (by order)]
      by_cases hij : i = j
      · subst hij; exact Or.inr ⟨by omega, hj, rfl⟩
      · -- A later range starts after the end of range i, and so after a.
        exfalso
        have := hv.hi_lt_lo i j (by omega) hj
        have := hge i (le_refl _) (by omega)
        have := hv.1 i (by omega)
        rcases hlo with hlo | ⟨-, -, hlo⟩ <;> subst hlo <;> order
  · by_cases hm : l[j]!.hi ≤ hi
    · rw [max_eq_left hm]
      rcases hhi with hhi | ⟨k, hk1, hk2, hk3, hk4⟩
      · exact Or.inl hhi
      · exact Or.inr ⟨k, hk1, by omega, hk3, hk4⟩
    · rw [max_eq_right (by order)]
      exact Or.inr ⟨j, h1, by omega, hj, rfl⟩
  · intro x
    -- [lo, hi) and range j overlap or touch, so their union is [min, max).
    have hu := Set.ext_iff.mp
      (Set.Ico_union_Ico' (a := lo) (b := hi) (c := l[j]!.lo) (d := l[j]!.hi)
        (by order) (by order)) x
    simp only [Set.mem_union, Set.mem_Ico] at hu
    rw [MemBetween.step hj h1, ← hu, hmem x, or_assoc]

/-- When the merge loop stops, the merged range lies strictly between the
ranges before `i` and the ranges from `j` on. -/
theorem merge_inv.gaps {l : List (Range T)} {i : Nat} {a b lo hi : T} {j : Nat} (hv : Valid l)
    (hbefore : i > 0 → l[i - 1]!.hi < a)
    (h : merge_inv l i a b lo hi j) (hstop : j < l.length → b < l[j]!.lo) :
    (i > 0 → l[i - 1]!.hi < lo) ∧ (j < l.length → hi < l[j]!.lo) := by
  obtain ⟨h1, h2, h3, h4, h5, hlo, hhi, -⟩ := h
  constructor
  · intro hi0
    rcases hlo with hlo | ⟨-, hl2, hl3⟩
    · have := hbefore hi0; subst hlo; order
    · have := hv.hi_lt_lo (i - 1) i (by omega) hl2
      subst hl3; order
  · intro hj
    rcases hhi with hhi | ⟨k, hk1, hk2, hk3, hk4⟩
    · have := hstop hj; subst hhi; order
    · have := hv.hi_lt_lo k j hk2 hj; subst hk4; order

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem IntervalSet.merge_from_loop.spec (ord : core.cmp.Ord T) (cp : core.marker.Copy T)
    (ho : LawfulOrd ord) (self : IntervalSet T) (a b lo hi : T) (i j : Usize)
    (hv : Valid self.ranges.val)
    (hge : ∀ k, i.val ≤ k → k < self.ranges.val.length → a ≤ self.ranges.val[k]!.hi)
    (h : merge_inv self.ranges.val i.val a b lo hi j.val) :
    IntervalSet.merge_from_loop ord cp self b lo hi j ⦃ r =>
      merge_inv self.ranges.val i.val a b r.1 r.2.1 r.2.2.val ∧
      (r.2.2.val < self.ranges.val.length → b < self.ranges.val[r.2.2.val]!.lo) ⦄ := by
  unfold IntervalSet.merge_from_loop
  apply loop.spec_decr_nat (fun p => self.ranges.val.length - p.2.2.val)
    (fun p => merge_inv self.ranges.val i.val a b p.1 p.2.1 p.2.2.val) _ _ _ ?_ h
  clear h
  rintro ⟨lo, hi, j⟩ hinv
  simp only at hinv
  unfold IntervalSet.merge_from_loop.body
  simp only [ho.lt, ho.le, ho.gt]
  step*
  all_goals try (split_ifs <;> step*)
  all_goals simp only [← getElem!_pos, decide_eq_true_eq] at *
  all_goals subst_vars
  -- Continue: the invariant holds for the merged range, and j grew.
  all_goals first
    | (refine ⟨?_, by scalar_tac⟩
       have hst := merge_inv.step hv hge hinv (by scalar_tac) (by assumption)
       rw [show (j1 : Nat) = j.val + 1 by scalar_tac]
       convert hst using 2 <;> simp only [min_def, max_def] <;> split_ifs <;> first | rfl | order)
    -- Exit: the next range starts after b, or there is none.
    | exact ⟨hinv, fun _ => by order⟩
    | exact ⟨hinv, fun h => absurd h (by scalar_tac)⟩
    | fail "merge_from loop: no proof for this part"

/-- `merge_from i a b` merges `[a, b)` with the ranges from `i` on that
overlap or touch it, when `i` is the first range that ends at or after `a`. -/
theorem IntervalSet.merge_from.spec (ord : core.cmp.Ord T) (cp : core.marker.Copy T)
    (ho : LawfulOrd ord) (self : IntervalSet T) (i : Usize) (a b : T)
    (hv : Valid self.ranges.val) (hab : a < b) (hfirst : IsFirstEnding self.ranges.val a i.val) :
    IntervalSet.merge_from ord cp self i a b ⦃ r =>
      merge_inv self.ranges.val i.val a b r.1 r.2.1 r.2.2.val ∧
      (r.2.2.val < self.ranges.val.length → b < self.ranges.val[r.2.2.val]!.lo) ⦄ := by
  unfold IntervalSet.merge_from
  apply IntervalSet.merge_from_loop.spec ord cp ho self a b a b i i hv hfirst.2.2
  -- On entry, [lo, hi) = [a, b) and no range has been merged yet.
  refine ⟨le_refl _, hfirst.1, le_refl _, hab, le_refl _, Or.inl rfl, Or.inl rfl, fun x => ?_⟩
  simp only [MemBetween]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨k, h1, h2, -⟩)
    · exact h
    · omega

omit [LinearOrder T] [Inhabited T] in
/-- The first copy loop copies `v[0..i]`. -/
theorem IntervalSet.splice_loop0.spec (v : alloc.vec.Vec (Range T)) (i : Usize)
    (out : alloc.vec.Vec (Range T)) (k : Usize)
    (hi : i.val ≤ v.val.length) (hk : k.val ≤ i.val) (hout : out.val = v.val.take k.val) :
    IntervalSet.splice_loop0 v i out k ⦃ r => r.val = v.val.take i.val ⦄ := by
  unfold IntervalSet.splice_loop0
  apply loop.spec_decr_nat (fun p => i.val - p.2.val)
    (fun p => p.2.val ≤ i.val ∧ p.1.val = v.val.take p.2.val) _ _ _ ?_ ⟨hk, hout⟩
  rintro ⟨out, k⟩ ⟨hk, hout⟩
  simp only at hk hout
  unfold IntervalSet.splice_loop0.body
  step*
  · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    simp only [out1_post, hout, k1_post, r_post]
    rw [List.take_add_one]
    simp [List.getElem?_eq_getElem (show k.val < v.val.length by scalar_tac)]

omit [LinearOrder T] [Inhabited T] in
/-- The second copy loop appends `v[j..]`. -/
theorem IntervalSet.splice_loop1.spec (v : alloc.vec.Vec (Range T))
    (out : alloc.vec.Vec (Range T)) (pre : List (Range T)) (j k : Usize)
    (hjk : j.val ≤ k.val) (hk : k.val ≤ v.val.length)
    (hroom : pre.length + (v.val.length - j.val) ≤ Usize.max)
    (hout : out.val = pre ++ (v.val.drop j.val).take (k.val - j.val)) :
    IntervalSet.splice_loop1 v out k ⦃ r => r.val = pre ++ v.val.drop j.val ⦄ := by
  unfold IntervalSet.splice_loop1
  apply loop.spec_decr_nat (fun p => v.val.length - p.2.val)
    (fun p => j.val ≤ p.2.val ∧ p.2.val ≤ v.val.length ∧
      p.1.val = pre ++ (v.val.drop j.val).take (p.2.val - j.val)) _ _ _ ?_ ⟨hjk, hk, hout⟩
  rintro ⟨out, k⟩ ⟨hjk, hk, hout⟩
  simp only at hjk hk hout
  unfold IntervalSet.splice_loop1.body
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

omit [LinearOrder T] [Inhabited T] in
/-- `splice v i r j` is `v[..i] ++ [r] ++ v[j..]`. It needs room for one more range. -/
theorem IntervalSet.splice.spec (ord : core.cmp.Ord T) (cp : core.marker.Copy T)
    (v : alloc.vec.Vec (Range T)) (i : Usize) (r : Range T) (j : Usize)
    (hij : i.val ≤ j.val) (hj : j.val ≤ v.val.length) (hroom : v.val.length < Usize.max) :
    IntervalSet.splice ord cp v i r j ⦃ out => out.val = v.val.take i.val ++ r :: v.val.drop j.val ⦄ := by
  unfold IntervalSet.splice
  step with IntervalSet.splice_loop0.spec as ⟨ out, hout ⟩
  · simp
  step*
  step with IntervalSet.splice_loop1.spec v out1 (v.val.take i.val ++ [r]) j j as ⟨ out2, hout2 ⟩
  · simp [out1_post, hout]
  simpa only [List.append_assoc, List.singleton_append] using hout2

/-! ### The new list -/

omit [LinearOrder T] in
theorem getElem!_splice (l : List (Range T)) (i j : Nat) (r : Range T) (p : Nat)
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

omit [LinearOrder T] [Inhabited T] in
theorem length_splice (l : List (Range T)) (i j : Nat) (r : Range T) (hi : i ≤ j)
    (hj : j ≤ l.length) :
    (l.take i ++ r :: l.drop j).length = i + 1 + (l.length - j) := by
  simp; omega

/-- Replacing `l[i..j]` by `r` keeps the list valid, when `r` is non-empty
and fits between `l[i - 1]` and `l[j]`. -/
theorem Valid.splice {l : List (Range T)} {i j : Nat} {r : Range T} (hv : Valid l)
    (hi : i ≤ j) (hj : j ≤ l.length) (hr : r.lo < r.hi)
    (hbefore : i > 0 → l[i - 1]!.hi < r.lo)
    (hafter : j < l.length → r.hi < l[j]!.lo) :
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
theorem Mem.splice {l : List (Range T)} {i j : Nat} {r : Range T} (x : T)
    (hi : i ≤ j) (hj : j ≤ l.length) :
    Mem (l.take i ++ r :: l.drop j) x ↔
      MemBetween l 0 i x ∨ (r.lo ≤ x ∧ x < r.hi) ∨ MemBetween l j l.length x := by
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
theorem Mem.split {l : List (Range T)} {i j : Nat} (x : T) :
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
theorem IntervalSet.insert_range.spec (ord : core.cmp.Ord T) (cp : core.marker.Copy T)
    (ho : LawfulOrd ord) (self : IntervalSet T) (a b : T)
    (hv : Valid self.ranges.val) (hroom : self.ranges.val.length < Usize.max) :
    IntervalSet.insert_range ord cp self a b ⦃ s =>
      Valid s.ranges.val ∧
      ∀ x, Mem s.ranges.val x ↔ Mem self.ranges.val x ∨ (a ≤ x ∧ x < b) ⦄ := by
  unfold IntervalSet.insert_range
  simp only [ho.ge, bind_ok, decide_eq_true_eq]
  split
  · -- An empty range adds nothing.
    simp only [WP.spec_ok]
    refine ⟨hv, fun x => ?_⟩
    have : ¬ (a ≤ x ∧ x < b) := by intro ⟨h1, h2⟩; order
    simp [this]
  rename_i hab
  have hab : a < b := by order
  step with IntervalSet.first_ending_at_or_after.spec ord cp ho as ⟨ i, hfirst ⟩
  obtain ⟨hil, hlt, hge⟩ := hfirst
  have hbefore : i.val > 0 → self.ranges.val[i.val - 1]!.hi < a :=
    fun h => hlt _ (by omega)
  step with IntervalSet.merge_from.spec ord cp ho self i a b hv hab ⟨hil, hlt, hge⟩ as
    ⟨ lo, hi, j, hmerge, hstop ⟩
  have hgaps := hmerge.gaps hv hbefore hstop
  obtain ⟨hij, hjl, hlo, -, hhi, -, -, hmem⟩ := hmerge
  step with IntervalSet.splice.spec ord cp self.ranges i (Range.mk lo hi) j hij hjl hroom as
    ⟨ out, hout ⟩
  simp only [hout]
  refine ⟨hv.splice hij hjl (by order) hgaps.1 hgaps.2, fun x => ?_⟩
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

/-! ### The assumptions hold for `u32` -/

/-- Rust's `Ord` for `u32` computes `U32`'s order, so the specs above apply to
`IntervalSet<u32>`. -/
theorem LawfulOrd.u32 : LawfulOrd core.cmp.OrdU32 where
  lt a b := by simp [core.cmp.impls.PartialOrdU32.lt, liftFun2]
  le a b := by simp [core.cmp.impls.PartialOrdU32.le, liftFun2]
  gt a b := by simp [core.cmp.impls.PartialOrdU32.gt, liftFun2]
  ge a b := by simp [core.cmp.impls.PartialOrdU32.ge, liftFun2]

end playground
