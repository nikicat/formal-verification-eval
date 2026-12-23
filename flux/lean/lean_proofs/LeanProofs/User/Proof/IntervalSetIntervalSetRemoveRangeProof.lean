import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetRemoveRange

namespace F

variable {s m : Arr IntervalSetRange} {n i j a b c x : Int}

/-- What `trim` keeps: a valid set, between `s[i - 1]` and `s[j]`, that holds
what the ranges `i..j` do outside `[a, b)`. -/
theorem trimmed.spec (h : trimmed s i j a b m c) (hv : valid s n) (hab : a < b)
    (hf : first_ending s n a i) (hg : first_starting s n i b j) :
    0 ≤ c ∧ valid m c ∧ (0 < i → 0 < c → hi s (i - 1) < lo m 0) ∧
    (0 < c → j < n → hi m (c - 1) < lo s j) ∧
    ∀ x, MemIn m 0 c x ↔ MemIn s i j x ∧ ¬ (a ≤ x ∧ x < b) := by
  obtain ⟨⟨_, hbef⟩, haft⟩ := hf
  obtain ⟨⟨_, hin⟩, hst⟩ := hg
  by_cases hij : i < j
  case neg =>
    obtain rfl : c = 0 := by simpa [trimmed, b2i, hij] using h.1.1
    exact ⟨by omega, ⟨fun _ _ => by omega, fun _ _ => by omega⟩, by omega, by omega,
      fun x => ⟨fun h => absurd h (MemIn.empty (by omega)), fun h => absurd h.1 (MemIn.empty (by omega))⟩⟩
  have hai := haft i (by omega)
  have hbj := hin (j - 1) (by omega)
  have hvi := hv.1 i (by omega)
  have hvj := hv.1 (j - 1) (by omega)
  have hprev : 0 < i → hi s (i - 1) < lo s i ∧ hi s (i - 1) < a := fun _ =>
    ⟨hv.hi_lt_lo (by omega) (by omega) (by omega), hbef _ (by omega)⟩
  have hnext : j < n → hi s (j - 1) < lo s j ∧ b ≤ lo s j := fun h =>
    ⟨hv.hi_lt_lo (by omega) (by omega) h, hst h⟩
  -- Below `a` only range `i` counts, and from `b` on only range `j - 1`.
  have hmem : ∀ x, MemIn s i j x ∧ ¬ (a ≤ x ∧ x < b) ↔
      (lo s i ≤ x ∧ x < a) ∨ (b ≤ x ∧ x < hi s (j - 1)) := by
    intro x
    constructor
    · rintro ⟨⟨k, _, _, _⟩, _⟩
      by_cases hx : x < a
      · by_cases e : k = i
        · subst e; omega
        · have := hv.hi_lt_lo (i := i) (j := k) (by omega) (by omega) (by omega); omega
      · by_cases e : k = j - 1
        · subst e; omega
        · have := hv.hi_lt_lo (i := k) (j := j - 1) (by omega) (by omega) (by omega); omega
    · rintro (_ | _)
      · exact ⟨⟨i, by omega⟩, by omega⟩
      · exact ⟨⟨j - 1, by omega⟩, by omega⟩
  simp only [hmem]
  obtain ⟨⟨hc, hl⟩, hr⟩ := h
  simp only [hij, true_and] at hc hl hr
  by_cases h1 : lo s i < a <;> by_cases h2 : b < hi s (j - 1) <;>
    simp only [h1, h2, b2i, ite_true, ite_false, true_implies] at hc hl hr <;> subst hc
  · refine ⟨by omega, ⟨fun p _ => ?_, fun p _ => ?_⟩, by omega, ?_, fun x => ⟨?_, ?_⟩⟩
    · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> omega
    · obtain rfl : p = 0 := by omega
      rw [show (0 : Int) + 1 = 1 from rfl]; omega
    · intro _ hj; have := hnext hj; rw [show (1 : Int) + 1 - 1 = 1 from rfl]; omega
    · rintro ⟨p, _⟩
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> omega
    · rintro (_ | _)
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
  · refine ⟨by omega, ⟨fun p _ => ?_, fun p _ => by omega⟩, by omega, ?_, fun x => ⟨?_, ?_⟩⟩
    · obtain rfl : p = 0 := by omega
      omega
    · intro _ hj; have := hnext hj; rw [show (1 : Int) + 0 - 1 = 0 from rfl]; omega
    · rintro ⟨p, _⟩
      obtain rfl : p = 0 := by omega
      omega
    · rintro (_ | _)
      · exact ⟨0, by omega⟩
      · omega
  · refine ⟨by omega, ⟨fun p _ => ?_, fun p _ => by omega⟩, by omega, ?_, fun x => ⟨?_, ?_⟩⟩
    · obtain rfl : p = 0 := by omega
      omega
    · intro _ hj; have := hnext hj; rw [show (0 : Int) + 1 - 1 = 0 from rfl]; omega
    · rintro ⟨p, _⟩
      obtain rfl : p = 0 := by omega
      omega
    · rintro (_ | _)
      · omega
      · exact ⟨0, by omega⟩
  · exact ⟨by omega, ⟨fun _ _ => by omega, fun _ _ => by omega⟩, by omega, by omega,
      fun x => ⟨fun ⟨_, _⟩ => by omega, by omega⟩⟩

theorem IntervalSetIntervalSetRemoveRange_proof : IntervalSetIntervalSetRemoveRange := by
  unfold IntervalSetIntervalSetRemoveRange
  intro s a b hv _ _ _ _
  refine ⟨fun hab i hf _ _ => ⟨hf.1.1.2, fun j hg _ _ => ⟨hg.1.1, fun m hm _ _ => ⟨hg.1.1, fun o ho _ => ?_⟩⟩⟩,
    fun _ x => propext ⟨fun h => ⟨h, by omega⟩, And.left⟩⟩
  have := hf.1.1
  have := hg.1.1
  obtain ⟨hc, hvm, hl, hr, hmem⟩ := hm.spec hv (by omega) hf hg
  refine ⟨ho.valid hv hvm (by omega) (by omega) (by omega) hc hl hr fun _ _ _ =>
    hv.hi_lt_lo (by omega) (by omega) (by omega), fun x => propext ?_⟩
  rw [ho.mem (by omega) hc (by omega), mem_iff_memIn,
    MemIn.split (s := s.elems) (n := s.len) (i := i) (j := j) (by omega) (by omega) (by omega), hmem]
  -- Ranges before `i` end before `a`; those from `j` on start at `b` or later.
  have hbef : MemIn s.elems 0 i x → x < a := fun ⟨k, _⟩ => by have := hf.1.2 k (by omega); omega
  have haft : MemIn s.elems j s.len x → b ≤ x := fun ⟨k, _⟩ => by
    have := hg.2 (by omega)
    by_cases e : k = j
    · subst e; omega
    · have := hv.hi_lt_lo (i := j) (j := k) (by omega) (by omega) (by omega)
      have := hv.1 j (by omega); omega
  grind

end F
