import Playground.Spec
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std

namespace playground

/-! # Checks on the specs themselves

A proof only shows that the code meets its spec. These checks are about the
specs: that they say what was meant, and that a later edit cannot quietly
weaken them.

1. **Uniqueness.** Each spec allows exactly one answer. So any code that
   meets it returns the same result as any other, and a spec that got
   looser would break these theorems.
2. **Spec tests.** On concrete inputs, the expected answer meets the spec,
   and wrong answers do not, including the ones the bugs in `demo/` and
   PR #1 returned.
3. **Contract tests.** The tests above restate the spec's formula, so they
   pass whatever happens to the contract itself. These apply the contract
   (`isqrt.spec`, `lower_bound.spec`) to concrete inputs and prove the
   exact answer from it alone. A weakened contract no longer forces the
   answer, and a new precondition no longer holds for the input: either
   way the build fails (`scripts/spec-mutations.py` measures this).
-/

/-! ## Uniqueness -/

/-- At most one `r` has `r² ≤ n < (r+1)²`. -/
theorem isqrt_spec_unique (n r r' : Nat)
    (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1))
    (h1' : r' * r' ≤ n) (h2' : n < (r' + 1) * (r' + 1)) : r = r' := by
  rcases Nat.lt_trichotomy r r' with h | h | h
  · have : (r + 1) * (r + 1) ≤ r' * r' := Nat.mul_le_mul h h
    omega
  · exact h
  · have : (r' + 1) * (r' + 1) ≤ r * r := Nat.mul_le_mul h h
    omega

/-- At most one index splits `l` into `< x`, then `≥ x`. Sortedness is not
even needed: the element at the smaller of two candidates would have to
be both `< x` and `≥ x`. -/
theorem IsLowerBound.unique {l : List U32} {x : U32} {r r' : Nat}
    (h : IsLowerBound l x r) (h' : IsLowerBound l x r') : r = r' := by
  obtain ⟨hr, hlt, hge⟩ := h
  obtain ⟨hr', hlt', hge'⟩ := h'
  rcases Nat.lt_trichotomy r r' with c | c | c
  · have := hlt' r c; have := hge r (le_refl r) (by omega); omega
  · exact c
  · have := hlt r' c; have := hge' r' (le_refl r') (by omega); omega

/-- `insert_sorted`'s postcondition determines the resulting vector. -/
theorem insert_sorted_post_unique {v : List U32} {x : U32} {w w' : List U32}
    (h : ∃ k, IsLowerBound v x k ∧ w = v.insertIdx k x)
    (h' : ∃ k, IsLowerBound v x k ∧ w' = v.insertIdx k x) : w = w' := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨k', hk', rfl⟩ := h'
  rw [hk.unique hk']

/-! ## Spec tests -/

-- `isqrt`: the right answers, and the neighbours that are wrong.
example : 362 * 362 ≤ 131072 ∧ 131072 < 363 * 363 := by decide
example : ¬ (363 * 363 ≤ 131072) := by decide
example : 65535 * 65535 ≤ 4294967295 ∧ 4294967295 < 65536 * 65536 := by decide

-- `lower_bound`: with duplicates, the answer is the *first* copy.
example : IsLowerBound [3#u32, 3#u32, 3#u32] 3#u32 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i h; omega
  · intro i _ h; simp at h; interval_cases i <;> simp

-- PR #1 returned a later copy: index 1 in `[3, 3, 3]`. The spec rejects it.
example : ¬ IsLowerBound [3#u32, 3#u32, 3#u32] 3#u32 1 := by
  intro ⟨_, hlt, _⟩
  have := hlt 0 (by omega)
  simp at this

-- The off-by-one in `demo/`: `x` above every element gave `len - 1`
-- instead of `len`. The spec rejects it.
example : ¬ IsLowerBound [1#u32, 3#u32, 5#u32] 9#u32 2 := by
  intro ⟨_, _, hge⟩
  have := hge 2 (le_refl 2) (by simp)
  simp at this

example : IsLowerBound [1#u32, 3#u32, 5#u32] 9#u32 3 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i h; interval_cases i <;> simp
  · intro i h1 h2; simp at h2; omega

-- `Sorted` accepts sorted lists and rejects unsorted ones.
example : Sorted [1#u32, 3#u32, 3#u32, 5#u32] := by
  intro i j hij hj
  simp at hj
  interval_cases j <;> interval_cases i <;> simp

example : ¬ Sorted [3#u32, 1#u32] := by
  intro h
  have := h 0 1 (by omega) (by simp)
  simp at this

-- `insert_sorted`: inserting 4 into `[1, 3, 5]` can only give `[1, 3, 4, 5]`.
example (w : List U32)
    (h : ∃ k, IsLowerBound [1#u32, 3#u32, 5#u32] 4#u32 k ∧
      w = [1#u32, 3#u32, 5#u32].insertIdx k 4#u32) :
    w = [1#u32, 3#u32, 4#u32, 5#u32] := by
  have hk : IsLowerBound [1#u32, 3#u32, 5#u32] 4#u32 2 := by
    refine ⟨by simp, ?_, ?_⟩
    · intro i h; interval_cases i <;> simp
    · intro i h1 h2; simp at h2; interval_cases i; simp
  rw [insert_sorted_post_unique h ⟨2, hk, rfl⟩]
  rfl

/-! ## Contract tests -/

/-- `isqrt.spec` forces `isqrt 131072 = 362`. -/
theorem isqrt_contract_131072 : isqrt 131072#u32 ⦃ r => r.val = 362 ⦄ :=
  WP.spec_mono (isqrt.spec 131072#u32) fun r ⟨h1, h2⟩ =>
    isqrt_spec_unique 131072 r.val 362 (by simpa using h1) (by simpa using h2) (by decide) (by decide)

/-- `isqrt.spec` forces `isqrt u32::MAX = 65535`, so a precondition that
excludes large inputs breaks this too. -/
theorem isqrt_contract_max : isqrt 4294967295#u32 ⦃ r => r.val = 65535 ⦄ :=
  WP.spec_mono (isqrt.spec 4294967295#u32) fun r ⟨h1, h2⟩ =>
    isqrt_spec_unique 4294967295 r.val 65535 (by simpa using h1) (by simpa using h2) (by decide) (by decide)

/-- `[3, 3, 3]` as a slice. -/
def threes : Slice U32 := Slice.from [3#u32, 3#u32, 3#u32] (by scalar_tac)

theorem threes_val : threes.val = [3#u32, 3#u32, 3#u32] := Slice.from_val _ _

/-- `lower_bound.spec` forces the first copy among duplicates: index 0 in
`[3, 3, 3]`. -/
theorem lower_bound_contract_first_copy : lower_bound threes 3#u32 ⦃ r => r.val = 0 ⦄ := by
  have hs : Sorted threes.val := by
    rw [threes_val]
    intro i j hij hj
    simp at hj
    interval_cases j <;> interval_cases i <;> simp
  have h0 : IsLowerBound [3#u32, 3#u32, 3#u32] 3#u32 0 := by
    refine ⟨by simp, ?_, ?_⟩
    · intro i h; omega
    · intro i _ h; simp at h; interval_cases i <;> simp
  exact WP.spec_mono (lower_bound.spec _ 3#u32 hs) fun r h => (threes_val ▸ h).unique h0

end playground
