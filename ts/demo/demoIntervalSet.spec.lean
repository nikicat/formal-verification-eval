import «demoIntervalSet.types»

/-! Lemmas about `Pure.validFrom` and `Pure.memFrom`, which `lsc` compiles
    from the recursive TypeScript functions in `intervalSet.ts`. They turn
    the recursive definitions into the index form the proofs reason with. -/

/-- `validFrom s i`: every range from `i` on is non-empty and ends before the next starts. -/
theorem validFrom_iff (s : Array Range) (i : Nat) :
    Pure.validFrom s i = true ↔
      (∀ k, i ≤ k → k < s.size → s[k]!.lo < s[k]!.hi) ∧
      (∀ k, i ≤ k → k + 1 < s.size → s[k]!.hi < s[k + 1]!.lo) := by
  induction i using Pure.validFrom.induct s with
  | case1 i h =>
    rw [Pure.validFrom, ite_eq_left h]
    exact ⟨fun _ => ⟨fun k _ _ => by omega, fun k _ _ => by omega⟩, fun _ => rfl⟩
  | case2 i h hne =>
    rw [Pure.validFrom, ite_eq_right h, ite_eq_left hne]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hall _
    exact hne (hall i (le_refl _) (by omega))
  | case3 i h hne hstep =>
    rw [Pure.validFrom, ite_eq_right h, ite_eq_right hne, ite_eq_left hstep]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ hall
    exact hstep.2 (hall i (le_refl _) hstep.1)
  | case4 i h hne hstep ih =>
    rw [Pure.validFrom, ite_eq_right h, ite_eq_right hne, ite_eq_right hstep, ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k hk hks => ?_, fun k hk hks => ?_⟩
      · rcases Nat.eq_or_lt_of_le hk with rfl | hk
        · exact not_not.mp hne
        · exact h1 k hk hks
      · rcases Nat.eq_or_lt_of_le hk with rfl | hk
        · exact not_not.mp (fun h' => hstep ⟨hks, h'⟩)
        · exact h2 k hk hks
    · rintro ⟨h1, h2⟩
      exact ⟨fun k hk hks => h1 k (by omega) hks, fun k hk hks => h2 k (by omega) hks⟩

theorem valid_iff (s : Array Range) :
    Pure.valid s = true ↔
      (∀ k, k < s.size → s[k]!.lo < s[k]!.hi) ∧
      (∀ k, k + 1 < s.size → s[k]!.hi < s[k + 1]!.lo) := by
  rw [Pure.valid, validFrom_iff]
  simp

/-- In a valid set, a range ends before every later range starts. -/
theorem valid_hi_lt_lo (s : Array Range) (h : Pure.valid s = true) :
    ∀ k m, k < m → m < s.size → s[k]!.hi < s[m]!.lo := by
  rw [valid_iff] at h
  intro k m hkm hm
  induction m, hkm using Nat.le_induction with
  | base => exact h.2 k hm
  | succ n hn ih =>
    have := ih (by omega)
    have := h.1 n (by omega)
    have := h.2 n hm
    omega

/-- In a valid set, the ends increase. -/
theorem valid_hi_mono (s : Array Range) (h : Pure.valid s = true) :
    ∀ k m, k ≤ m → m < s.size → s[k]!.hi ≤ s[m]!.hi := by
  intro k m hkm hm
  rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
  · exact le_refl _
  · have := valid_hi_lt_lo s h k m hlt hm
    have := ((valid_iff s).mp h).1 m hm
    omega

/-- `memFrom s i x`: `x` is in one of the ranges from `i` on. -/
theorem memFrom_iff (s : Array Range) (i : Nat) (x : Int) :
    Pure.memFrom s i x = true ↔
      ∃ k, i ≤ k ∧ k < s.size ∧ s[k]!.lo ≤ x ∧ x < s[k]!.hi := by
  induction i using Pure.memFrom.induct s x with
  | case1 i h =>
    rw [Pure.memFrom, ite_eq_left h]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k hk hks; omega
  | case2 i h hin =>
    rw [Pure.memFrom, ite_eq_right h, ite_eq_left hin]
    exact ⟨fun _ => ⟨i, le_refl _, by omega, hin⟩, fun _ => rfl⟩
  | case3 i h hin ih =>
    rw [Pure.memFrom, ite_eq_right h, ite_eq_right hin, ih]
    constructor
    · rintro ⟨k, hk, hks, hx⟩; exact ⟨k, by omega, hks, hx⟩
    · rintro ⟨k, hk, hks, hx⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact absurd hx hin
      · exact ⟨k, hk, hks, hx⟩

theorem mem_iff (s : Array Range) (x : Int) :
    Pure.mem s x = true ↔ ∃ k, k < s.size ∧ s[k]!.lo ≤ x ∧ x < s[k]!.hi := by
  rw [Pure.mem, memFrom_iff]
  simp

/-! The array `insertRange` returns, `[...s.slice(0, i), r, ...s.slice(j)]`,
    which `lsc` writes as `s.extract 0 i ++ #[r] ++ s.extract j`. -/

theorem splice_size (s : Array Range) (i j : Nat) (r : Range) (hij : i ≤ j) (hj : j ≤ s.size) :
    (s.extract 0 i ++ #[r] ++ s.extract j).size = i + 1 + (s.size - j) := by
  simp; omega

theorem splice_get (s : Array Range) (i j k : Nat) (r : Range) (hij : i ≤ j) (hj : j ≤ s.size)
    (hk : k < i + 1 + (s.size - j)) :
    (s.extract 0 i ++ #[r] ++ s.extract j)[k]! =
      if k < i then s[k]! else if k = i then r else s[k - i - 1 + j]! := by
  have hsz := splice_size s i j r hij hj
  rw [getElem!_pos _ _ (by omega)]
  split_ifs with h1 h2
  · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega),
      Array.getElem_extract, getElem!_pos _ _ (by omega)]
    simp
  · subst h2
    rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by simp)]
    simp
  · rw [Array.getElem_append_right (by simp; omega), Array.getElem_extract, getElem!_pos _ _ (by omega)]
    congr 1
    simp; omega
