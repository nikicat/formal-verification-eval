import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.ContractSplitRange

namespace F

theorem ContractSplitRange_proof : ContractSplitRange := by
  unfold ContractSplitRange
  rintro s ⟨_, h0⟩ t ⟨_, h1⟩ u ⟨_, h2⟩ v ⟨_, h3⟩
  simp [h3, h2, h1, h0]

end F
