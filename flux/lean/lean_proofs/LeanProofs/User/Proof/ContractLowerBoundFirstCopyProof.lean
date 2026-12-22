import LeanProofs.User.Lib.Arr
import LeanProofs.Flux.VC.ContractLowerBoundFirstCopy

namespace F

theorem ContractLowerBoundFirstCopy_proof : ContractLowerBoundFirstCopy := by
  unfold ContractLowerBoundFirstCopy
  intro a h _ _ _ _
  simp only [h, sorted, get_put]
  refine ⟨fun i j _ => by split <;> split <;> grind, fun r hr _ _ => ?_⟩
  by_cases e : r = 0
  · exact e
  · have := hr.1.2 0 (by have := hr.1.1; omega)
    simp [get_put] at this

end F
