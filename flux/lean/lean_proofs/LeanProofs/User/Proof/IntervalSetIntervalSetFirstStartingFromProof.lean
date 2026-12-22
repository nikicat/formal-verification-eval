import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetFirstStartingFrom

namespace F

theorem IntervalSetIntervalSetFirstStartingFrom_proof : IntervalSetIntervalSetFirstStartingFrom := by
  unfold IntervalSetIntervalSetFirstStartingFrom
  refine ⟨fun s' n' j i s n b => s' = s ∧ n' = n ∧ i ≤ j ∧ j ≤ n ∧ ∀ k, i ≤ k ∧ k < j → lo s k < b,
    fun i s n b _ _ j => first_starting s n i b j, fun _ _ _ _ _ _ _ _ _ => True, ?_⟩
  intro i s b _ _ _ _ _
  refine ⟨⟨rfl, rfl, by omega, by omega, fun k _ => by omega⟩, ?_⟩
  rintro ⟨s', n'⟩ j ⟨hs, hn, _, _, hk⟩ _ _ _
  dsimp only at *
  subst hs hn
  refine ⟨fun _ => ⟨⟨by omega, hk⟩, fun _ => by omega⟩, fun _ => ⟨fun _ => trivial, fun _ _ _ _ _ =>
    ⟨fun h => ⟨⟨by omega, hk⟩, fun _ => Int.not_lt.1 h⟩, fun h =>
      ⟨by omega, rfl, rfl, by omega, by omega, fun k _ => ?_⟩⟩⟩, id⟩
  by_cases e : k = j
  · exact e ▸ h
  · exact hk k (by omega)

end F
