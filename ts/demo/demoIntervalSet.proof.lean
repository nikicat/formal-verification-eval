import «demoIntervalSet.def»

set_option velvet.semantics.termination "total"

prove_correct firstEndingAtOrAfter by
  velvet_vcgen [firstEndingAtOrAfter] with (expose_names; try finish)
  -- s[mid].hi < x: every range up to mid ends before x, as the ends increase.
  · intro k _ hk
    have := valid_hi_mono s require_1 k ((lo + hi) / 2) (by omega) (by omega)
    omega
  -- s[mid].hi >= x: every range from mid on ends at or after x.
  · intro k hk hks
    have := valid_hi_mono s require_1 ((lo + hi) / 2) k hk hks
    omega

prove_correct contains by
  velvet_vcgen [contains] with (expose_names; try finish)
  -- x can only be in range i: the ranges before it end before x, and the
  -- ranges after it start after range i ends, which is at or after x.
  apply Bool.eq_iff_iff.mpr
  rw [mem_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨_t0, h1, h2, h3⟩
  · rintro ⟨k, hk, hlo, hhi⟩
    have hge : _t0 ≤ k := by
      by_contra hlt
      have := ensures_3 k (by omega) (by omega)
      omega
    rcases Nat.eq_or_lt_of_le hge with rfl | hlt
    · exact ⟨⟨hk, hlo⟩, hhi⟩
    · have := valid_hi_lt_lo s require_1 _t0 k hlt hk
      have := ensures_4 _t0 (le_refl _) (by omega)
      omega

prove_correct insertRange by
  velvet_vcgen [insertRange] with (expose_names; try finish)
  -- `within lo hi x` is `lo <= x < hi` (a function only so Dafny has a trigger).
  all_goals (try simp only [Pure.within, decide_eq_true_eq] at invariant_6)
  -- The merge loop. Range j is taken in only if it starts at or before b;
  -- it ends at or after a (it comes from i on), so it overlaps or touches
  -- what is merged so far. When j > i, range j starts after every range
  -- before it, so it can only raise hi, not lower lo.
  all_goals try (
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at h_loop
    obtain ⟨hj, hjb⟩ := h_loop
    have hv := ((valid_iff s).mp require_1).1
    have hlt := valid_hi_lt_lo s require_1
    have f1 := hv j hj
    have f2 := ensures_4 j invariant_1 hj
    have e1 : ((↑(j + 1) : ℤ) - 1).toNat = j := by omega
    have e2 : ((↑j : ℤ) - 1).toNat = j - 1 := by omega
    rw [e2] at invariant_4
    try rw [e1]
    -- What the loop has merged so far: lo ≤ a and b ≤ hi; and when j > i,
    -- range j starts after lo.
    have hbounds : lo ≤ a ∧ b ≤ hi ∧ (_t1 < j → lo ≤ s[j]!.lo) := by
      rcases Nat.eq_or_lt_of_le invariant_1 with heq | hlt'
      · obtain ⟨h1, h2⟩ := invariant_3 heq.symm
        exact ⟨by omega, by omega, fun h => absurd h (by omega)⟩
      · obtain ⟨h1, h2⟩ := invariant_4 hlt'
        have g1 := hv _t1 (by omega)
        have g2 := hlt _t1 j hlt' hj
        refine ⟨by rw [h1]; exact min_le_left _ _, by rw [h2]; exact le_max_left _ _, fun _ => ?_⟩
        rw [h1]; exact le_trans (min_le_right _ _) (by omega)
    obtain ⟨b1, b2, b3⟩ := hbounds
    first
    -- invariant_3: j + 1 = i cannot hold.
    | (intro h; exfalso; omega)
    -- invariant_4: the new lo and hi are the min and max.
    | (intro hlt'
       rcases Nat.eq_or_lt_of_le invariant_1 with heq | hlt''
       · obtain ⟨h1, h2⟩ := invariant_3 heq.symm
         subst heq
         constructor <;> simp only [min_def, max_def] <;> split_ifs <;> omega
       · obtain ⟨h1, h2⟩ := invariant_4 hlt''
         have g1 := hv _t1 (by omega)
         have g2 := hlt _t1 j hlt'' hj
         have g3 := hlt (j - 1) j (by omega) hj
         constructor <;> simp only [min_def, max_def] at * <;> split_ifs at * <;> omega)
    -- invariant_5: every range merged lies inside [lo, hi).
    | (intro k hk1 hk2
       rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hk | rfl
       · have := invariant_5 k hk1 hk; omega
       · omega)
    -- invariant_6: [lo, hi) has no gap.
    | (intro x hx
       simp only [Pure.within, decide_eq_true_eq] at hx
       obtain ⟨hx1, hx2⟩ := hx
       by_cases hin : lo ≤ x ∧ x < hi
       · rcases invariant_6 x hin with h | ⟨k, hk1, hk2, hk3⟩
         · exact Or.inl h
         · exact Or.inr ⟨k, hk1, by omega, hk3⟩
       · exact Or.inr ⟨j, invariant_1, by omega, by omega, by omega⟩))
  -- After the loop: the result is s[..i], then [lo, hi), then s[j..].
  -- On entry, [lo, hi) is [a, b).
  all_goals try (intro x hx; simp only [Pure.within, decide_eq_true_eq] at hx; exact Or.inl hx)
  all_goals (
    have hv := (valid_iff s).mp require_1
    have hlt := valid_hi_lt_lo s require_1
    have hexit : j < s.size → b < s[j]!.lo := by
      intro hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h_loop
      exact h_loop hj
    have e2 : ((↑j : ℤ) - 1).toNat = j - 1 := by omega
    rw [e2] at invariant_4
    have hlohi : lo ≤ a ∧ b ≤ hi := by
      rcases Nat.eq_or_lt_of_le invariant_1 with heq | hlt'
      · obtain ⟨h1, h2⟩ := invariant_3 heq.symm
        omega
      · obtain ⟨h1, h2⟩ := invariant_4 hlt'
        rw [h1, h2]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
    -- The merged range ends before range j starts ...
    have hend : j < s.size → hi < s[j]!.lo := by
      intro hj
      have hb := hexit hj
      rcases Nat.eq_or_lt_of_le invariant_1 with heq | hlt'
      · obtain ⟨_, h2⟩ := invariant_3 heq.symm
        omega
      · obtain ⟨_, h2⟩ := invariant_4 hlt'
        have hp := hlt (j - 1) j (by omega) hj
        rw [h2]
        exact max_lt hb hp
    -- ... and starts after range i - 1 ends.
    have hstart : 0 < _t1 → s[_t1 - 1]!.hi < lo := by
      intro h0
      have ha := ensures_3 (_t1 - 1) (by omega) (by omega)
      rcases Nat.eq_or_lt_of_le invariant_1 with heq | hlt'
      · obtain ⟨h1, _⟩ := invariant_3 heq.symm
        omega
      · obtain ⟨h1, _⟩ := invariant_4 hlt'
        have hp := hlt (_t1 - 1) _t1 (by omega) (by omega)
        rw [h1]
        exact lt_min ha hp
    have hsz := splice_size s _t1 j { lo := lo, hi := hi } invariant_1 invariant_2
    have hget := fun k hk => splice_get s _t1 j k { lo := lo, hi := hi } invariant_1 invariant_2 hk
    first
    -- ensures_1: the result is valid.
    | (rw [valid_iff, hsz]
       constructor
       · intro k hk
         rw [hget k hk]
         split_ifs with h1 h2
         · exact hv.1 k (by omega)
         · show lo < hi
           omega
         · exact hv.1 _ (by omega)
       · intro k hk
         rw [hget k (by omega), hget (k + 1) hk]
         rcases lt_trichotomy (k + 1) _t1 with h | h | h
         · rw [ite_eq_left (by omega), ite_eq_left h]
           exact hv.2 k (by omega)
         · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
           show s[k]!.hi < lo
           rw [show k = _t1 - 1 by omega]
           exact hstart (by omega)
         · rcases Nat.eq_or_lt_of_le (show _t1 ≤ k by omega) with h' | h'
           · rw [ite_eq_right (by omega), ite_eq_left h'.symm, ite_eq_right (by omega), ite_eq_right (by omega)]
             show hi < s[k + 1 - _t1 - 1 + j]!.lo
             rw [show k + 1 - _t1 - 1 + j = j by omega]
             exact hend (by omega)
           · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
             rw [show k + 1 - _t1 - 1 + j = (k - _t1 - 1 + j) + 1 by omega]
             exact hv.2 _ (by omega))
    -- ensures_2: it holds exactly s and [a, b).
    | (intro x
       rw [mem_iff, mem_iff, hsz]
       constructor
       · rintro ⟨k, hk, h1, h2⟩
         rw [hget k hk] at h1 h2
         split_ifs at h1 h2 with c1 c2
         · exact Or.inl ⟨k, by omega, h1, h2⟩
         · rcases invariant_6 x ⟨h1, h2⟩ with h | ⟨m, hm1, hm2, hm3⟩
           · exact Or.inr h
           · exact Or.inl ⟨m, by omega, hm3⟩
         · exact Or.inl ⟨_, by omega, h1, h2⟩
       · rintro (⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩)
         · by_cases c1 : k < _t1
           · refine ⟨k, by omega, ?_⟩
             rw [hget k (by omega), ite_eq_left c1]
             exact ⟨h1, h2⟩
           · by_cases c2 : j ≤ k
             · refine ⟨k - j + _t1 + 1, by omega, ?_⟩
               rw [hget _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                 show k - j + _t1 + 1 - _t1 - 1 + j = k by omega]
               exact ⟨h1, h2⟩
             · have := invariant_5 k (by omega) (by omega)
               refine ⟨_t1, by omega, ?_⟩
               rw [hget _t1 (by omega), ite_eq_right (by omega), ite_eq_left rfl]
               exact ⟨by show lo ≤ x; omega, by show x < hi; omega⟩
         · refine ⟨_t1, by omega, ?_⟩
           rw [hget _t1 (by omega), ite_eq_right (by omega), ite_eq_left rfl]
           exact ⟨by show lo ≤ x; omega, by show x < hi; omega⟩))

prove_correct firstStartingFrom by
  velvet_vcgen [firstStartingFrom] with (expose_names; try finish)

prove_correct trim by
  velvet_vcgen [trim] with finish [Pure.trim]

prove_correct removeRange by
  velvet_vcgen [removeRange] with (expose_names; try finish)
  all_goals (
    subst ensures_1_2
    have hv := (valid_iff s).mp require_1
    have hlt := valid_hi_lt_lo s require_1
    have hab : a < b := by omega
    have hsz := splice2_size s (Pure.trim s _t2 _t3 a b) _t2 _t3 ensures_1_1 ensures_2_1
    have hget := fun k hk => splice2_get s (Pure.trim s _t2 _t3 a b) _t2 _t3 k ensures_1_1 ensures_2_1 hk
    obtain ⟨tv1, tv2⟩ := trim_valid s _t2 _t3 a b require_1 hab ensures_2_1
      (fun k hk => ensures_3 k (by omega) hk) ensures_4 ensures_3_1 ensures_4_1
    have tm := fun x => trim_mem s _t2 _t3 a b x require_1 ensures_2_1 ensures_4 ensures_3_1
    generalize Pure.trim s _t2 _t3 a b = mid at *)
  -- The result is valid.
  case ensures_1 =>
       rw [valid_iff, hsz]
       constructor
       · intro k hk
         rw [hget k hk]
         split_ifs with h1 h2
         · exact hv.1 k (by omega)
         · exact (tv1 (k - _t2) (by omega)).1
         · exact hv.1 _ (by omega)
       · intro k hk
         rw [hget k (by omega), hget (k + 1) hk]
         split_ifs with h1 h2 h3 h4 h3 h4 h3 h4
         all_goals first
           | omega
           | exact hv.2 k (by omega)
           | (rw [show k + 1 - _t2 = 0 by omega, show k = _t2 - 1 by omega]
              exact (tv1 0 (by omega)).2.1 (by omega))
           | (rw [show k + 1 - _t2 - mid.size + _t3 = _t3 by omega, show k = _t2 - 1 by omega]
              exact hlt (_t2 - 1) _t3 (by omega) (by omega))
           | (rw [show k + 1 - _t2 = k - _t2 + 1 by omega]
              exact tv2 (k - _t2) (by omega))
           | (rw [show k + 1 - _t2 - mid.size + _t3 = _t3 by omega]
              exact (tv1 (k - _t2) (by omega)).2.2 (by omega))
           | (rw [show k + 1 - _t2 - mid.size + _t3
                    = (k - _t2 - mid.size + _t3) + 1 by omega]
              exact hv.2 _ (by omega))
  -- It holds what s holds, outside [a, b).
  case ensures_2 =>
       intro x
       have tm := tm x
       rw [mem_iff, mem_iff, hsz]
       constructor
       · rintro ⟨k, hk, h1, h2⟩
         rw [hget k hk] at h1 h2
         split_ifs at h1 h2 with c1 c2
         · have := ensures_3 k (by omega) c1
           exact ⟨⟨k, by omega, h1, h2⟩, by omega⟩
         · obtain ⟨⟨m, hm1, hm2, hm3⟩, hx⟩ := tm.mp ⟨k - _t2, by omega, h1, h2⟩
           exact ⟨⟨m, by omega, hm3⟩, hx⟩
         · have hj : _t3 < s.size := by omega
           have hb := ensures_4_1 hj
           have : s[_t3]!.lo ≤ s[k - _t2 - mid.size + _t3]!.lo := by
             rcases Nat.eq_or_lt_of_le (show _t3 ≤ k - _t2 - mid.size + _t3 by omega) with h | h
             · rw [← h]
             · have := hlt _t3 _ h (by omega)
               have := hv.1 _t3 hj
               omega
           exact ⟨⟨_, by omega, h1, h2⟩, by omega⟩
       · rintro ⟨⟨k, hk, h1, h2⟩, hx⟩
         by_cases c1 : k < _t2
         · exact ⟨k, by omega, by rw [hget k (by omega), ite_eq_left c1]; exact ⟨h1, h2⟩⟩
         · by_cases c2 : _t3 ≤ k
           · have hk' : k - _t3 + _t2 + mid.size < _t2 + mid.size + (s.size - _t3) := by
               clear tm hget hsz tv1 tv2; omega
             refine ⟨k - _t3 + _t2 + mid.size, hk', ?_⟩
             rw [hget _ hk', ite_eq_right (by clear tm hget hsz tv1 tv2; omega),
               ite_eq_right (by clear tm hget hsz tv1 tv2; omega),
               show k - _t3 + _t2 + mid.size - _t2 - mid.size + _t3 = k by omega]
             exact ⟨h1, h2⟩
           · obtain ⟨m, hm, hm1, hm2⟩ := tm.mpr ⟨⟨k, by omega, by omega, h1, h2⟩, hx⟩
             refine ⟨_t2 + m, by omega, ?_⟩
             rw [hget _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show _t2 + m - _t2 = m by omega]
             exact ⟨hm1, hm2⟩
