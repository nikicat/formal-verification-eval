import Aeneas
import Playground.Funs
open Aeneas Aeneas.Std Result ControlFlow

namespace playground

/-! # `isqrt`

Spec: for every `n : u32`, `isqrt n` does not panic and returns `⌊√n⌋`,
stated without square roots as `r² ≤ n < (r+1)²`.
-/

/-- What stays true across every iteration of the binary search: the
answer lies in `[lo, hi]`. -/
def isqrt_inv (n : Nat) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ lo * lo ≤ n ∧ n < (hi + 1) * (hi + 1)

theorem isqrt_loop.spec (n lo hi : U32) (h : isqrt_inv n.val lo.val hi.val) :
    isqrt_loop n lo hi ⦃ r => r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) ⦄ := by
  unfold isqrt_loop
  -- Loop rule: the invariant holds on entry, is preserved by the body, and
  -- the measure `hi - lo` strictly decreases on every `continue`.
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val)
    (fun p => isqrt_inv n.val p.1.val p.2.val) _ _ _ ?_ h
  rintro ⟨lo, hi⟩ ⟨hle, hlo, hhi⟩
  simp only at hle hlo hhi
  unfold isqrt_loop.body
  simp only [step_simps]
  spec_split
  · -- `lo < hi`: one more iteration. `let*` steps through one Rust
    -- operation; each one that can fail (overflow, underflow, division by
    -- zero) must be shown not to.
    let* ⟨ i, i_post, i_post1 ⟩ ← U32.sub_spec
    let* ⟨ i1, i1_post ⟩ ← U32.div_spec
    let* ⟨ mid, mid_post, mid_post1 ⟩ ← U32.sub_spec
    have hmid_lo : lo.val < mid.val := by scalar_tac
    have hmid_hi : mid.val ≤ hi.val := by scalar_tac
    let* ⟨ i2, i2_post ⟩ ← U32.div_spec  -- needs `mid ≠ 0`: from `lo < mid`
    spec_split
    · -- `mid <= n / mid`, i.e. `mid² ≤ n`: the answer is at least `mid`.
      simp only [step_simps]
      have hsq : mid.val * mid.val ≤ n.val :=
        (Nat.le_div_iff_mul_le (by omega)).mp (by scalar_tac)
      exact ⟨⟨hmid_hi, hsq, hhi⟩, by omega⟩
    · -- `n / mid < mid`, i.e. `n < mid²`: the answer is below `mid`.
      let* ⟨ hi1, hi1_post, hi1_post1 ⟩ ← U32.sub_spec
      have hsq : n.val < mid.val * mid.val :=
        (Nat.div_lt_iff_lt_mul (by omega)).mp (by scalar_tac)
      have : hi1.val + 1 = mid.val := by omega
      exact ⟨⟨by omega, hlo, by rw [this]; exact hsq⟩, by omega⟩
  · -- `lo >= hi`: the loop exits with `lo`, and the invariant forces `lo = hi`.
    simp only [step_simps]
    have : lo.val = hi.val := by scalar_tac
    exact ⟨hlo, this ▸ hhi⟩

theorem isqrt.spec (n : U32) :
    isqrt n ⦃ r => r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) ⦄ := by
  unfold isqrt
  apply isqrt_loop.spec
  -- Initially `lo = 0`, `hi = n`, and `n < (n+1)²`.
  refine ⟨by simp, by simp, ?_⟩
  nlinarith

/-! # `lower_bound`

Spec: on a sorted slice, `lower_bound a x` does not panic and returns the
index `r ≤ len` that splits the slice into elements `< x` (before `r`) and
elements `≥ x` (from `r` on). That pins down the answer uniquely, including
the edge cases: `r = len` when every element is `< x`, and `r = 0` for an
empty slice.
-/

/-- `l` is sorted in non-decreasing order. -/
def Sorted (l : List U32) : Prop :=
  ∀ i j, i ≤ j → j < l.length → l[i]!.val ≤ l[j]!.val

/-- `r` splits `l` into elements `< x`, then elements `≥ x`. -/
def IsLowerBound (l : List U32) (x : U32) (r : Nat) : Prop :=
  r ≤ l.length ∧
  (∀ i, i < r → l[i]!.val < x.val) ∧
  (∀ i, r ≤ i → i < l.length → x.val ≤ l[i]!.val)

/-- Loop invariant: everything left of `lo` is `< x`, everything from `hi`
on is `≥ x`; the answer lies in `[lo, hi]`. -/
def lower_bound_inv (l : List U32) (x : U32) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ l.length ∧
  (∀ i, i < lo → l[i]!.val < x.val) ∧
  (∀ i, hi ≤ i → i < l.length → x.val ≤ l[i]!.val)

-- The `fail` below is only reached if some part cannot be proved; on the
-- current code it never is, which the linter would otherwise report.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem lower_bound_loop.spec (a : Slice U32) (x : U32) (hs : Sorted a.val) (lo hi : Usize)
    (h : lower_bound_inv a.val x lo.val hi.val) :
    lower_bound_loop a x lo hi ⦃ r => IsLowerBound a.val x r.val ⦄ := by
  unfold lower_bound_loop
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val)
    (fun p => lower_bound_inv a.val x p.1.val p.2.val) _ _ _ ?_ h
  clear h
  rintro ⟨lo, hi⟩ hinv
  simp only [lower_bound_inv] at hinv
  unfold lower_bound_loop.body
  -- `step*` walks the loop body, proves every arithmetic operation and
  -- index in bounds, and leaves the postcondition of each path: "invariant
  -- holds again and `hi - lo` shrank" for `continue`, "the result is a
  -- lower bound" for the exit.
  step*
  -- Split each one into its parts, written with `l[i]!` throughout…
  all_goals
    simp only [lower_bound_inv, IsLowerBound, Sorted, ← getElem!_pos] at *
    split_conjs
  -- …and close every part the same way: arithmetic, or sortedness applied
  -- at `mid` (or at `mid - 1`, for the early exit on the first copy of `x`).
  -- The proof does not follow the branches of the code, so a change to the
  -- code fails here only on a part that is no longer true.
  all_goals first
    | scalar_tac
    | grind
    | (intro i hi; have := hs i mid.val; grind)
    | (intro i hi; have := hs i (mid.val - 1); grind)
    | fail "lower_bound: no proof for this part of the loop invariant"

theorem lower_bound.spec (a : Slice U32) (x : U32) (hs : Sorted a.val) :
    lower_bound a x ⦃ r => IsLowerBound a.val x r.val ⦄ := by
  unfold lower_bound
  apply lower_bound_loop.spec a x hs
  -- Initially `lo = 0`, `hi = len`: both "known" regions are empty.
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro i h1 h2
  scalar_tac

/-! # `insert_sorted`

Spec: on a sorted `Vec` with room for one more element, `insert_sorted v x`
does not panic, and leaves `v` equal to `v` with `x` inserted at its lower
bound. The result is sorted again.

This is the `&mut` example. Aeneas translates `insert_sorted(v: &mut
Vec<u32>, x)` into a function that takes `v` and returns its new value, so
the spec is a plain statement about input and output lists.
-/

theorem getElem!_set_ne {α} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [getElem!_def, List.getElem?_set_ne h]

theorem getElem!_set_self {α} [Inhabited α] (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  simp [getElem!_def, List.getElem?_set_self h]

/-- Invariant of the loop that shifts the tail right: `v` is `orig` with
`[i, len)` moved one place right, and an arbitrary value at `i` (the hole
that travels left until it reaches `pos`). -/
def shift_inv (orig : List U32) (pos i : Nat) (v : List U32) : Prop :=
  pos ≤ i ∧ i ≤ orig.length ∧ v.length = orig.length + 1 ∧
  (∀ j, j < i → v[j]! = orig[j]!) ∧
  (∀ j, i < j → j ≤ orig.length → v[j]! = orig[j - 1]!)

theorem insert_sorted_loop.spec (orig : List U32) (pos : Usize) (v : alloc.vec.Vec U32)
    (i : Usize) (h : shift_inv orig pos.val i.val v.val) :
    insert_sorted_loop v pos i ⦃ w => shift_inv orig pos.val pos.val w.val ⦄ := by
  unfold insert_sorted_loop
  apply loop.spec_decr_nat (fun p => p.2.val)
    (fun p => shift_inv orig pos.val p.2.val p.1.val) _ _ _ ?_ h
  clear h
  rintro ⟨v, i⟩ ⟨hpos, hile, hlen, hleft, hright⟩
  simp only at hpos hile hlen hleft hright
  have hset : ∀ x, (v.set i x).val = v.val.set i.val x := by simp
  unfold insert_sorted_loop.body
  step*
  all_goals
    simp only [shift_inv, ← getElem!_pos] at *
    split_conjs
  all_goals try first
    | scalar_tac
    | (subst_vars; simp_lists [*]; done)
  -- What is left: `v[i] = v[i-1]` writes `orig[i-1]` into the hole at `i`.
  -- Below the new hole `i-1` nothing moved…
  · subst_vars
    intro j hj
    rw [hset, getElem!_set_ne _ _ _ _ (by scalar_tac)]
    exact hleft j (by scalar_tac)
  -- …at `i` is now `orig[i-1]`, and above `i` nothing moved.
  · subst_vars
    intro j hj1 hj2
    rw [hset]
    by_cases hji : j = i.val
    · subst hji
      rw [getElem!_set_self _ _ _ (by scalar_tac), i1_post]
      exact hleft _ (by scalar_tac)
    · rw [getElem!_set_ne _ _ _ _ (Ne.symm hji)]
      exact hright j (by scalar_tac) hj2

theorem getElem!_insertIdx {α} [Inhabited α] (l : List α) (k j : Nat) (x : α)
    (hk : k ≤ l.length) :
    (l.insertIdx k x)[j]! = if j < k then l[j]! else if j = k then x else l[j - 1]! := by
  rw [getElem!_def, getElem!_def, getElem!_def, List.getElem?_insertIdx]
  split_ifs <;> first | rfl | omega

/-- When the hole has reached `pos`, writing `x` into it gives `orig` with
`x` inserted at `pos`. -/
theorem shift_inv.set_eq_insertIdx {orig w : List U32} {pos : Nat} (x : U32)
    (h : shift_inv orig pos pos w) : w.set pos x = orig.insertIdx pos x := by
  obtain ⟨-, hk, hlen, hleft, hright⟩ := h
  apply List.ext_getElem! (by simp [hlen, List.length_insertIdx_of_le_length hk])
  intro j
  rw [getElem!_insertIdx _ _ _ _ hk]
  split_ifs with h1 h2
  · rw [getElem!_set_ne _ _ _ _ (by omega)]; exact hleft j h1
  · subst h2; exact getElem!_set_self _ _ _ (by omega)
  · rw [getElem!_set_ne _ _ _ _ (by omega)]
    by_cases hj : j ≤ orig.length
    · exact hright j (by omega) hj
    · simp [getElem!_def, List.getElem?_eq_none (show w.length ≤ j by omega),
        List.getElem?_eq_none (show orig.length ≤ j - 1 by omega)]

/-- Inserting `x` at its lower bound keeps a sorted list sorted. -/
theorem Sorted.insertIdx {l : List U32} {x : U32} {k : Nat} (hs : Sorted l)
    (hk : IsLowerBound l x k) : Sorted (l.insertIdx k x) := by
  obtain ⟨hk, hlt, hge⟩ := hk
  intro i j hij hj
  simp only [List.length_insertIdx_of_le_length hk] at hj
  rw [getElem!_insertIdx _ _ _ _ hk, getElem!_insertIdx _ _ _ _ hk]
  split_ifs <;> first
    | exact le_refl _
    | exact hs _ _ (by omega) (by omega)
    | exact Nat.le_of_lt (hlt _ (by omega))
    | exact hge _ (by omega) (by omega)

theorem insert_sorted.spec (v : alloc.vec.Vec U32) (x : U32) (hs : Sorted v.val)
    (hroom : v.length < Usize.max) :
    insert_sorted v x ⦃ w =>
      ∃ k, IsLowerBound v.val x k ∧ w.val = v.val.insertIdx k x ∧ Sorted w.val ⦄ := by
  unfold insert_sorted
  -- `lower_bound(v, x)` sees `v` through `Deref` as a slice of the same list.
  have hderef : (alloc.vec.Vec.deref v).val = v.val := by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  step with lower_bound.spec as ⟨ pos, hpos ⟩
  rw [hderef] at hpos
  have hk := hpos.1
  step*
  -- The shift loop starts with the hole at the end, where `push` put `x`.
  step with insert_sorted_loop.spec v.val as ⟨ v2, hv2 ⟩
  · refine ⟨by scalar_tac, by scalar_tac, by simp [v1_post], ?_, ?_⟩
    · intro j hj
      have : j < v.val.length := by scalar_tac
      simp [v1_post, getElem!_def, List.getElem?_append_left this]
    · intro j hj1 hj2; scalar_tac
  -- Finally `v[pos] = x` fills the hole.
  step*
  have hset : (v2.set pos x).val = v2.val.set pos.val x := by simp
  refine ⟨pos.val, hpos, ?_, ?_⟩ <;> rw [index_mut_back_post, hset]
  · exact hv2.set_eq_insertIdx x
  · rw [hv2.set_eq_insertIdx x]; exact hs.insertIdx hpos

end playground
