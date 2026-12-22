import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetTrim

namespace F

theorem IntervalSetIntervalSetTrim_proof : IntervalSetIntervalSetTrim := by
  unfold IntervalSetIntervalSetTrim
  refine ⟨fun _ _ m c i j s _ a b _ _ => trimmed s i j a b m c,
    fun _ _ _ _ _ _ _ _ _ _ => True,
    fun m c i _ s _ a _ _ _ =>
      c = b2i (lo s i < a) ∧ (lo s i < a → lo m 0 = lo s i ∧ hi m 0 = a),
    fun _ _ _ _ _ _ _ _ _ _ _ _ => True,
    fun m c i j s _ a b _ _ _ _ => trimmed s i j a b m c, ?_⟩
  intro i j s a b _ _ _ _ _ _ _ _ _ m0 hm0 _
  refine ⟨fun h => ?_, fun h _ => ⟨fun _ => trivial, by omega, fun _ _ _ _ _ => ⟨?_, ?_, ?_⟩⟩,
    fun _ _ h => h⟩
  · simp [trimmed, b2i, h, hm0]
  · intro h'
    change ¬ lo s.elems i < a at h'
    simp [b2i, h', hm0]
  · intro h' _
    change lo s.elems i < a at h'
    simp only [hm0, b2i, h', ite_true, true_implies]
    exact ⟨rfl, rfl, rfl⟩
  · rintro m1 ⟨hc, hl⟩
    refine ⟨by omega, fun _ => trivial, by omega, fun _ _ _ _ _ => ⟨fun h' => ?_, fun h' _ => ?_, fun _ h => h⟩⟩
    · change ¬ b < hi s.elems (j - 1) at h'
      simp only [trimmed, h, h', true_and, false_implies, and_true]
      exact ⟨by simp [hc, b2i], hl⟩
    · change b < hi s.elems (j - 1) at h'
      simp only [trimmed, h, h', true_and, true_implies]
      rw [hc]
      refine ⟨⟨by simp [b2i], fun hlt => ?_⟩, ?_⟩
      · simp only [lo, hi] at hl hlt ⊢
        rw [get_put, ite_eq_right (by simp [b2i, hlt])]
        exact hl hlt
      · unfold lo hi
        rw [get_put, ite_eq_left rfl]
        exact ⟨rfl, rfl⟩

end F
