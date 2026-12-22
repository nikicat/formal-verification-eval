import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetMergeFrom

namespace F

/-- `[l, u)` is `[a, b)` with the ranges `i..j` merged into it. -/
structure Merging (s : Arr IntervalSetRange) (n i a b l u j : Int) : Prop where
  bounds : i ≤ j ∧ j ≤ n ∧ l ≤ a ∧ b ≤ u
  left : l = a ∨ (i < j ∧ l = lo s i)
  right : u = b ∨ ∃ k, i ≤ k ∧ k < j ∧ u = hi s k
  covers : ∀ x, (l ≤ x ∧ x < u) ↔ (a ≤ x ∧ x < b) ∨ MemIn s i j x

variable {s : Arr IntervalSetRange} {n i a b l u j : Int}

theorem Merging.step (h : Merging s n i a b l u j) (hv : valid s n) (hf : first_ending s n a i)
    (_ : a < b) (hj : j < n) (hb : lo s j ≤ b) :
    Merging s n i a b (if lo s j < l then lo s j else l) (if hi s j > u then hi s j else u) (j + 1) := by
  obtain ⟨⟨_, _, _, _⟩, hl, hr, hc⟩ := h
  have ha : a ≤ hi s j := hf.2 j (by omega)
  have := hf.1.1
  constructor
  · split <;> split <;> omega
  · split
    · rcases hl with _ | ⟨h1, h2⟩
      · by_cases e : i = j
        · subst e; exact .inr ⟨by omega, rfl⟩
        · have := hv.hi_lt_lo (i := i) (j := j) (by omega) (by omega) hj
          have := hf.2 i (by omega); omega
      · have := hv.hi_lt_lo (i := i) (j := j) (by omega) h1 hj
        have := hf.2 i (by omega); omega
    · rcases hl with h | ⟨_, h⟩
      · exact .inl h
      · exact .inr ⟨by omega, h⟩
  · split
    · exact .inr ⟨j, by omega, by omega, rfl⟩
    · rcases hr with h | ⟨k, _, _, h⟩
      · exact .inl h
      · exact .inr ⟨k, by omega, by omega, h⟩
  · intro x
    rw [MemIn.succ (by omega), ← or_assoc, ← hc x]
    split <;> split <;> omega

theorem Merging.done (h : Merging s n i a b l u j) (hv : valid s n) (hf : first_ending s n a i)
    (he : j < n → b < lo s j) : merged s n i a b l u j := by
  obtain ⟨⟨_, _, _, _⟩, hl, hr, hc⟩ := h
  have := hf.1.1
  refine ⟨⟨⟨by omega, fun _ => ?_⟩, fun hj => ?_⟩, fun x => propext ((hc x).trans (or_congr .rfl ?_))⟩
  · rcases hl with _ | ⟨_, h⟩
    · have := hf.1.2 (i - 1) (by omega); omega
    · have := hv.hi_lt_lo (i := i - 1) (j := i) (by omega) (by omega) (by omega); omega
  · rcases hr with _ | ⟨k, _, _, h⟩
    · have := he hj; omega
    · have := hv.hi_lt_lo (i := k) (j := j) (by omega) (by omega) hj; omega
  · exact ⟨fun ⟨k, _⟩ => ⟨k, by omega⟩, fun ⟨k, _⟩ => ⟨k, by omega⟩⟩

theorem IntervalSetIntervalSetMergeFrom_proof : IntervalSetIntervalSetMergeFrom := by
  unfold IntervalSetIntervalSetMergeFrom
  refine ⟨fun s' n' l u j s n a b i => s' = s ∧ n' = n ∧ Merging s n i a b l u j,
    fun s n a b i _ _ l u j => Merging s n i a b l u j ∧ (j < n → b < lo s j),
    fun _ _ _ _ _ _ _ _ _ _ _ _ => True, fun _ _ _ _ _ _ _ _ _ _ _ _ => True,
    fun l' _ _ _ _ _ s _ l _ j => l' = if lo s j < l then lo s j else l,
    fun u' _ _ _ _ _ s _ _ u j _ => u' = if hi s j > u then hi s j else u, ?_⟩
  rintro s a b i ⟨hv, hab, hf⟩ _ _ _ _ _ _
  have := hf.1.1
  refine ⟨⟨rfl, rfl, by omega, .inl rfl, .inl rfl, fun x => ?_⟩, ?_⟩
  · exact ⟨.inl, fun h => h.resolve_right (MemIn.empty (by omega))⟩
  rintro ⟨s', n'⟩ l u j ⟨hs, hn, h⟩ _ _ _
  dsimp only at *
  subst hs hn
  have := h.bounds.1
  refine ⟨fun _ => ⟨h, fun _ => by omega⟩, fun hj => ⟨fun _ => trivial, fun _ _ _ _ _ =>
    ⟨fun hb => ⟨h, fun _ => Int.not_le.1 hb⟩, fun hb => ⟨fun _ => trivial, fun _ =>
      ⟨fun h => (ite_eq_right h).symm, fun h => (ite_eq_left h).symm, ?_⟩⟩⟩⟩, fun h => h.1.done hv hf h.2⟩
  rintro l' rfl
  refine ⟨fun h => (ite_eq_right h).symm, fun h => (ite_eq_left h).symm, ?_⟩
  rintro u' rfl
  exact ⟨by omega, rfl, rfl, h.step hv hf hab hj hb⟩

end F
