import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetInsertRange

namespace F

theorem IntervalSetIntervalSetInsertRange_proof : IntervalSetIntervalSetInsertRange := by
  unfold IntervalSetIntervalSetInsertRange
  intro s a b hv _ _ _ _
  refine ⟨fun hab i hf _ _ => ⟨by omega, ?_⟩, fun _ x => propext ⟨.inl, fun h => h.resolve_right (by omega)⟩⟩
  intro l u j hm _ _ _ _ _ _ m0 hm0 _ _ _
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hl⟩, hr⟩, hc⟩ := hm
  refine ⟨by omega, fun o ho _ => ?_⟩
  have := hf.1.1
  rw [hm0] at ho
  have h0 : get (put m0.elems 0 (.mkIntervalSetRange₀ l u)) 0 = .mkIntervalSetRange₀ l u := by rw [get_put, ite_eq_left rfl]
  constructor
  · refine ho.valid hv ⟨fun p _ => ?_, fun p _ => by omega⟩ (by omega) (by omega) (by omega) (by omega)
      (fun h _ => ?_) (fun _ h => ?_) (fun h => by omega)
    · obtain rfl : p = 0 := by omega
      unfold lo hi; rw [h0]; dsimp only; omega
    · have := hl h; unfold lo hi at *; rw [h0]; exact this
    · have := hr h; unfold lo hi at *; rw [show (0 : Int) + 1 - 1 = 0 from rfl, h0]; exact this
  · intro x
    apply propext
    rw [ho.mem (by omega) (by omega) (by omega), mem_iff_memIn,
      MemIn.split (s := s.elems) (n := s.len) (i := i) (j := j) (by omega) (by omega) (by omega), MemIn.succ (by omega)]
    have hc : (l ≤ x ∧ x < u) ↔ (a ≤ x ∧ x < b) ∨ MemIn s.elems i j x :=
      (Iff.of_eq (hc x)).trans (or_congr .rfl
        ⟨fun ⟨k, _⟩ => ⟨k, by omega⟩, fun ⟨k, _⟩ => ⟨k, by omega⟩⟩)
    unfold lo hi
    rw [h0, hc]
    have := @MemIn.empty (put m0.elems 0 (.mkIntervalSetRange₀ l u)) 0 0 x (by omega)
    grind

end F
