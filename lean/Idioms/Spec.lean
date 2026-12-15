import Aeneas
import Idioms.Funs
open Aeneas Aeneas.Std Result ControlFlow

namespace idioms

/-! # Idiomatic Rust: the Lean proofs

Proofs about what Aeneas extracts from `idioms/` (see `idioms/charon.args`):
four functions as written (`sum_for`, `sum_range`, `half_or_zero`,
`bigger`) and the loop rewrites of the others. The specs are those of the
Verus proofs in the same files.
-/

/-- `next` on a slice iterator: the element at the cursor, if any. -/
@[step]
theorem slice_iter_next.spec {T : Type} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it ⦃ (o, it') =>
      it'.slice = it.slice ∧ o = it.slice.val[it.i]? ∧
      it'.i = (if it.i < it.slice.length then it.i + 1 else it.i) ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i h
    have h' : it.i < it.slice.val.length := by simpa [Slice.length] using h
    simp [WP.spec_ok, Slice.length, h']; rfl
  · rename_i h
    have h' : ¬ it.i < it.slice.val.length := by simpa [Slice.length] using h
    simp [WP.spec_ok, Slice.length, h']

/-- `sum` of the elements, as naturals. -/
def total (l : List U32) : Nat := (l.map (·.val)).sum

theorem total_le (l : List U32) : total l ≤ l.length * U32.max := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *; scalar_tac

theorem take_succ {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; simp

theorem total_take_succ (l : List U32) (i : Nat) (h : i < l.length) :
    total (l.take (i + 1)) = total (l.take i) + l[i].val := by
  simp only [total, List.map_take]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem as_written.sum_for_loop.spec_gen (a : Slice U32) (it : core.slice.iter.Iter U32)
    (s : U64) (hs : it.slice = a) (hi : it.i ≤ a.length) (hlen : a.length < 2 ^ 32)
    (hsum : s.val = total (a.val.take it.i)) :
    as_written.sum_for_loop it s ⦃ r => r.val = total a.val ⦄ := by
  unfold as_written.sum_for_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => p.1.slice = a ∧ p.1.i ≤ a.length ∧ p.2.val = total (a.val.take p.1.i))
    _ _ _ ?_ ⟨hs, hi, hsum⟩
  rintro ⟨it, s⟩ ⟨hs, hi, hsum⟩
  simp only at hs hi hsum
  unfold as_written.sum_for_loop.body
  step with slice_iter_next.spec as ⟨ o, it1, h1, ho, h2 ⟩
  subst hs
  by_cases hlt : it.i < it.slice.length
  · rw [List.getElem?_eq_getElem (by simpa using hlt)] at ho
    subst ho
    simp only [hlt, ↓reduceIte] at h2
    have hb := total_le (it.slice.val.take (it.i + 1))
    have ht := total_take_succ it.slice.val it.i (by simpa using hlt)
    simp only [List.length_take] at hb
    step*
  · rw [List.getElem?_eq_none (by simpa using hlt)] at ho
    subst ho
    simp only [WP.spec_ok]
    have : it.i = it.slice.val.length := by simp [Slice.length] at hlt hi; omega
    rw [hsum, this, List.take_length]

theorem as_written.sum_for.spec (a : Slice U32) (hlen : a.length < 2 ^ 32) :
    as_written.sum_for a ⦃ r => r.val = total a.val ⦄ := by
  unfold as_written.sum_for
  step*
  apply as_written.sum_for_loop.spec_gen <;> simp_all [total]

/-! ## `sum_range`: a `for` loop over `0..n` -/

theorem as_written.sum_range.spec (n : U32) :
    as_written.sum_range n ⦃ r => r.val = n.val * (n.val - 1) / 2 ⦄ := by
  unfold as_written.sum_range as_written.sum_range_loop
  apply loop.spec_decr_nat (fun p => n.val - p.1.start.val)
    (fun p => p.1.end = n ∧ p.1.start.val ≤ n.val ∧
      p.2.val = p.1.start.val * (p.1.start.val - 1) / 2)
    _ _ _ ?_ ⟨rfl, by simp, by simp⟩
  rintro ⟨r, s⟩ ⟨hend, hle, hs⟩
  simp only at hend hle hs
  unfold as_written.sum_range_loop.body
  step as ⟨ o, r1, ho, hend1 ⟩
  split at ho
  · -- `start < n`: add `start`.
    obtain ⟨rfl, hstart⟩ := ho
    rename_i hlt
    generalize hx : r.start.val = x at *
    have hx32 : x < 2 ^ 32 := by have := r.start.hBounds; simp at this; omega
    -- x(x-1)/2 + x = (x+1)x/2 ≤ x² < 2⁶⁴
    have e : (x + 1) * x = x * (x - 1) + x * 2 := by
      rcases x with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have hle1 : x * (x - 1) / 2 + x ≤ x * x := by
      have := Nat.div_le_self (x * (x - 1)) 2
      rcases x with _ | m
      · simp
      · simp only [Nat.add_sub_cancel] at *; nlinarith
    have hle2 : x * x < 2 ^ 64 := by nlinarith
    step*
    have hi1 : i1.val = x := by rw [i1_post, ← hx]; simp
    refine ⟨by rw [hend1, hend], by scalar_tac, ?_, by scalar_tac⟩
    rw [s1_post, hs, hi1, hstart, Nat.add_sub_cancel, e, Nat.add_mul_div_right _ _ (by norm_num)]
  · -- `start = n`: done.
    obtain ⟨rfl, hstart⟩ := ho
    simp only [WP.spec_ok]
    rename_i hge
    have : r.start.val = n.val := by rw [hend] at hge; omega
    rw [hs, this]

/-! ## `half_or_zero`: `Option::map` and `unwrap_or` -/

theorem as_written.half_or_zero.spec (x : Option U32) :
    as_written.half_or_zero x ⦃ r => r.val = (match x with | some v => v.val / 2 | none => 0) ⦄ := by
  unfold as_written.half_or_zero
  simp only [core.option.Option.map, core.option.Option.unwrap_or,
    as_written.half_or_zero.closure.Insts.CoreOpsFunctionFnOnceTupleU32U32.call_once]
  cases x with
  | none => simp [WP.spec_ok]
  | some v =>
    have hd := U32.div_spec v (y := 2#u32) (by simp)
    cases h : v / 2#u32 <;> rw [h] at hd <;> simp_all [WP.spec_ok]

/-! ## `bigger`: a generic function over a trait -/

/-- The area of a shape, as a natural. -/
def area : as_written.Shape → Nat
  | .Square s => s.val * s.val
  | .Rect w h => w.val * h.val

theorem as_written.Shape.area.spec (sh : as_written.Shape) :
    as_written.Shape.Insts.IdiomsAs_writtenArea.area sh ⦃ r => r.val = area sh ⦄ := by
  unfold as_written.Shape.Insts.IdiomsAs_writtenArea.area
  cases sh <;> simp only [area] <;> step*

/-- For any `Area` whose `area` meets a spec `f`, `bigger` compares by `f`. -/
theorem as_written.bigger.spec {T : Type} (inst : as_written.Area T) (f : T → Nat)
    (hf : ∀ x, inst.area x ⦃ r => r.val = f x ⦄) (a b : T) :
    as_written.bigger inst a b ⦃ r => (r = true ↔ f b < f a) ⦄ := by
  unfold as_written.bigger
  step with hf a as ⟨ i, hi ⟩
  step with hf b as ⟨ j, hj ⟩
  simp [hi, hj]

theorem as_written.bigger_shape.spec (a b : as_written.Shape) :
    as_written.bigger as_written.Shape.Insts.IdiomsAs_writtenArea a b
      ⦃ r => (r = true ↔ area b < area a) ⦄ :=
  as_written.bigger.spec _ area as_written.Shape.area.spec a b

/-! ## The loop rewrites -/

/-- The prefix the loop has gone through, and the cursor is at its end. -/
theorem iter_done {T : Type} (it : core.slice.iter.Iter T) (hi : it.i ≤ it.slice.length)
    (hlt : ¬ it.i < it.slice.length) : it.slice.val.take it.i = it.slice.val := by
  simp [Slice.length] at hlt hi; rw [show it.i = it.slice.val.length by omega, List.take_length]

theorem rewritten.count_below_loop.spec_gen (a : Slice U32) (k : U32)
    (it : core.slice.iter.Iter U32) (n : Usize) (hs : it.slice = a) (hi : it.i ≤ a.length)
    (hn : n.val = ((a.val.take it.i).filter (fun x => x.val < k.val)).length) :
    rewritten.count_below_loop it k n
      ⦃ r => r.val = (a.val.filter (fun x => x.val < k.val)).length ⦄ := by
  unfold rewritten.count_below_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => p.1.slice = a ∧ p.1.i ≤ a.length ∧
      p.2.val = ((a.val.take p.1.i).filter (fun x => x.val < k.val)).length)
    _ _ _ ?_ ⟨hs, hi, hn⟩
  rintro ⟨it, n⟩ ⟨hs, hi, hn⟩
  simp only at hs hi hn
  unfold rewritten.count_below_loop.body
  step with slice_iter_next.spec as ⟨ o, it1, h1, ho, h2 ⟩
  subst hs
  by_cases hlt : it.i < it.slice.length
  · rw [List.getElem?_eq_getElem (by simpa using hlt)] at ho
    subst ho
    simp only [hlt, ↓reduceIte] at h2
    have ht := take_succ it.slice.val it.i (by simpa using hlt)
    have hb : n.val ≤ it.i := by
      rw [hn]; exact (List.length_filter_le _ _).trans (by simp)
    have hlen := it.slice.property
    simp only [Slice.length] at hlt hi ⊢
    split
    · step*
      refine ⟨h1, by omega, ?_, by omega⟩
      rw [h2, ht, List.filter_append, List.length_append, n1_post, hn]
      simp_all
    · simp only [WP.spec_ok]
      refine ⟨h1, by omega, ?_, by omega⟩
      rw [h2, ht, List.filter_append, List.length_append, hn]
      simp_all
  · rw [List.getElem?_eq_none (by simpa using hlt)] at ho
    subst ho
    simp only [WP.spec_ok]
    rw [hn, iter_done it hi hlt]

theorem rewritten.count_below.spec (a : Slice U32) (k : U32) :
    rewritten.count_below a k ⦃ r => r.val = (a.val.filter (fun x => x.val < k.val)).length ⦄ := by
  unfold rewritten.count_below
  step*
  apply rewritten.count_below_loop.spec_gen <;> simp_all

/-- `x` is in the largest-so-far position for the prefix `l`. -/
def IsMax (l : List U32) : Option U32 → Prop
  | none => l = []
  | some m => m ∈ l ∧ ∀ x ∈ l, x.val ≤ m.val

theorem rewritten.max_loop.spec_gen (a : Slice U32) (it : core.slice.iter.Iter U32)
    (best : Option U32) (hs : it.slice = a) (hi : it.i ≤ a.length)
    (hb : IsMax (a.val.take it.i) best) :
    rewritten.max_loop it best ⦃ r => IsMax a.val r ⦄ := by
  unfold rewritten.max_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => p.1.slice = a ∧ p.1.i ≤ a.length ∧ IsMax (a.val.take p.1.i) p.2)
    _ _ _ ?_ ⟨hs, hi, hb⟩
  rintro ⟨it, best⟩ ⟨hs, hi, hb⟩
  simp only at hs hi hb
  unfold rewritten.max_loop.body
  step with slice_iter_next.spec as ⟨ o, it1, h1, ho, h2 ⟩
  subst hs
  by_cases hlt : it.i < it.slice.length
  · rw [List.getElem?_eq_getElem (by simpa using hlt)] at ho
    subst ho
    simp only [hlt, ↓reduceIte] at h2
    have ht := take_succ it.slice.val it.i (by simpa using hlt)
    simp only [Slice.length] at hlt hi ⊢
    have hstep : ∀ m, (∀ y ∈ it.slice.val.take it.i, y.val ≤ m.val) →
        it.slice.val[it.i].val ≤ m.val → (m ∈ it.slice.val.take it.i ∨ m = it.slice.val[it.i]) →
        IsMax (it.slice.val.take (it.i + 1)) (some m) := by
      intro m hle hx hm
      simp only [IsMax, ht, List.mem_append, List.mem_singleton]
      refine ⟨hm, ?_⟩
      rintro y (hy | rfl)
      · exact hle y hy
      · exact hx
    cases best with
    | none =>
      simp only [WP.spec_ok]
      simp only [IsMax] at hb
      refine ⟨h1, by omega, ?_, by omega⟩
      rw [h2]
      exact hstep _ (by rw [hb]; simp) le_rfl (Or.inr rfl)
    | some m =>
      simp only [IsMax] at hb
      split
      · simp_all
      · rename_i heq
        cases heq
        split
        · simp only [WP.spec_ok]
          refine ⟨h1, by omega, ?_, by omega⟩
          rw [h2]
          exact hstep _ hb.2 (by scalar_tac) (Or.inl hb.1)
        · simp only [WP.spec_ok]
          refine ⟨h1, by omega, ?_, by omega⟩
          rw [h2]
          exact hstep _ (fun y hy => by have := hb.2 y hy; scalar_tac) le_rfl (Or.inr rfl)
  · rw [List.getElem?_eq_none (by simpa using hlt)] at ho
    subst ho
    simp only [WP.spec_ok]
    rw [← iter_done it hi hlt]; exact hb

theorem rewritten.max.spec (a : Slice U32) :
    rewritten.max a ⦃ r => IsMax a.val r ⦄ := by
  unfold rewritten.max
  step*
  apply rewritten.max_loop.spec_gen <;> simp_all [IsMax]

theorem rewritten.halves_loop.spec_gen (a : Slice U32) (it : core.slice.iter.Iter U32)
    (r : alloc.vec.Vec U32) (hs : it.slice = a) (hi : it.i ≤ a.length)
    (hr : r.val.map (·.val) = (a.val.take it.i).map (·.val / 2)) :
    rewritten.halves_loop it r ⦃ r => r.val.map (·.val) = a.val.map (·.val / 2) ⦄ := by
  unfold rewritten.halves_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => p.1.slice = a ∧ p.1.i ≤ a.length ∧
      p.2.val.map (·.val) = (a.val.take p.1.i).map (·.val / 2))
    _ _ _ ?_ ⟨hs, hi, hr⟩
  rintro ⟨it, r⟩ ⟨hs, hi, hr⟩
  simp only at hs hi hr
  unfold rewritten.halves_loop.body
  step with slice_iter_next.spec as ⟨ o, it1, h1, ho, h2 ⟩
  subst hs
  by_cases hlt : it.i < it.slice.length
  · rw [List.getElem?_eq_getElem (by simpa using hlt)] at ho
    subst ho
    simp only [hlt, ↓reduceIte] at h2
    have ht := take_succ it.slice.val it.i (by simpa using hlt)
    have hrl : r.val.length = it.i := by
      have := congrArg List.length hr; simp at this; simp [Slice.length] at hlt; omega
    have hlen := it.slice.property
    simp only [Slice.length] at hlt hi ⊢
    step*
    refine ⟨h1, by omega, ?_, by omega⟩
    rw [h2, ht, r1_post]
    simp only [List.map_append, hr, List.map_cons, List.map_nil, i_post]
  · rw [List.getElem?_eq_none (by simpa using hlt)] at ho
    subst ho
    simp only [WP.spec_ok]
    rw [hr, iter_done it hi hlt]

theorem rewritten.halves.spec (a : Slice U32) :
    rewritten.halves a ⦃ r => r.val.map (·.val) = a.val.map (·.val / 2) ⦄ := by
  unfold rewritten.halves
  step*
  apply rewritten.halves_loop.spec_gen <;> simp_all

theorem rewritten.remove_all_loop.spec_gen (a : Slice U32) (k : U32)
    (it : core.slice.iter.Iter U32) (kept : alloc.vec.Vec U32) (hs : it.slice = a)
    (hi : it.i ≤ a.length) (hk : kept.val = (a.val.take it.i).filter (· != k)) :
    rewritten.remove_all_loop it k kept ⦃ r => r.val = a.val.filter (· != k) ⦄ := by
  unfold rewritten.remove_all_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => p.1.slice = a ∧ p.1.i ≤ a.length ∧ p.2.val = (a.val.take p.1.i).filter (· != k))
    _ _ _ ?_ ⟨hs, hi, hk⟩
  rintro ⟨it, kept⟩ ⟨hs, hi, hk⟩
  simp only at hs hi hk
  unfold rewritten.remove_all_loop.body
  step with slice_iter_next.spec as ⟨ o, it1, h1, ho, h2 ⟩
  subst hs
  by_cases hlt : it.i < it.slice.length
  · rw [List.getElem?_eq_getElem (by simpa using hlt)] at ho
    subst ho
    simp only [hlt, ↓reduceIte] at h2
    have ht := take_succ it.slice.val it.i (by simpa using hlt)
    have hkl : kept.val.length ≤ it.i := by
      rw [hk]; exact (List.length_filter_le _ _).trans (by simp)
    have hlen := it.slice.property
    simp only [Slice.length] at hlt hi ⊢
    split
    · step*
      refine ⟨h1, by omega, ?_, by omega⟩
      rw [h2, ht, List.filter_append, kept1_post, hk]
      simp_all
    · simp only [WP.spec_ok]
      refine ⟨h1, by omega, ?_, by omega⟩
      rw [h2, ht, List.filter_append, hk]
      simp_all
  · rw [List.getElem?_eq_none (by simpa using hlt)] at ho
    subst ho
    simp only [WP.spec_ok]
    rw [hk, iter_done it hi hlt]

theorem rewritten.remove_all.spec (v : alloc.vec.Vec U32) (k : U32) :
    rewritten.remove_all v k ⦃ r => r.val = v.val.filter (· != k) ⦄ := by
  unfold rewritten.remove_all
  simp only [core.slice.Slice.iter]
  have := rewritten.remove_all_loop.spec_gen (alloc.vec.Vec.deref v) k ⟨alloc.vec.Vec.deref v, 0⟩
    (alloc.vec.Vec.new U32) rfl (by simp) (by simp [alloc.vec.Vec.new])
  simpa [alloc.vec.Vec.deref] using this

theorem rewritten.find_loop.spec_gen (a : Slice U32) (k : U32) (r : core.ops.range.Range Usize)
    (hend : r.end.val = a.length) (hle : r.start.val ≤ a.length)
    (hbefore : ∀ j < r.start.val, a.val[j]! ≠ k) :
    rewritten.find_loop r a k ⦃ res => match res with
      | some i => i.val < a.length ∧ a.val[i.val]! = k ∧ ∀ j < i.val, a.val[j]! ≠ k
      | none => ∀ j < a.length, a.val[j]! ≠ k ⦄ := by
  unfold rewritten.find_loop
  apply loop.spec_decr_nat (fun r => a.length - r.start.val)
    (fun r => r.end.val = a.length ∧ r.start.val ≤ a.length ∧ ∀ j < r.start.val, a.val[j]! ≠ k)
    _ _ _ ?_ ⟨hend, hle, hbefore⟩
  rintro r ⟨hend, hle, hbefore⟩
  unfold rewritten.find_loop.body
  step as ⟨ o, r1, ho, hend1 ⟩
  split at ho
  · obtain ⟨rfl, hstart⟩ := ho
    rename_i hlt
    have hlt' : r.start.val < a.val.length := by simp [Slice.length] at hend; omega
    step*
    · refine ⟨by scalar_tac, ?_, hbefore⟩
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
      simp_all
    · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      by_cases hjs : j = r.start.val
      · subst hjs
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
        simp_all
      · exact hbefore j (by omega)
  · obtain ⟨rfl, hstart⟩ := ho
    simp only [WP.spec_ok]
    rename_i hge
    intro j hj
    exact hbefore j (by omega)

theorem rewritten.find.spec (a : Slice U32) (k : U32) :
    rewritten.find a k ⦃ res => match res with
      | some i => i.val < a.length ∧ a.val[i.val]! = k ∧ ∀ j < i.val, a.val[j]! ≠ k
      | none => ∀ j < a.length, a.val[j]! ≠ k ⦄ := by
  unfold rewritten.find
  apply rewritten.find_loop.spec_gen <;> simp

theorem rewritten.double_sum.spec (a b : U32) :
    rewritten.double_sum a b ⦃ r => r.map (·.val) =
      if 2 * (a.val + b.val) ≤ U32.max then some (2 * (a.val + b.val)) else none ⦄ := by
  unfold rewritten.double_sum
  have hadd := U32.checked_add_bv_spec a b
  cases h : U32.checked_add a b with
  | none =>
    simp only [h] at hadd
    simp [lift, WP.spec_ok]
    scalar_tac
  | some s =>
    simp only [h] at hadd
    have hmul := U32.checked_mul_bv_spec s 2#u32
    simp [lift, WP.spec_ok]
    cases h2 : U32.checked_mul s 2#u32 with
    | none =>
      simp only [h2] at hmul
      simp only [show ¬ (2 * (a.val + b.val) ≤ U32.max) by scalar_tac, ↓reduceIte]; rfl
    | some t =>
      simp only [h2] at hmul
      simp only [show 2 * (a.val + b.val) ≤ U32.max by scalar_tac, ↓reduceIte,
        Option.map_some, Option.some.injEq]
      scalar_tac

end idioms
