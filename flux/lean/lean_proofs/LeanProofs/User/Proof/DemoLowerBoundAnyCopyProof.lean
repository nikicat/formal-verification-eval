import LeanProofs.User.Lib.Arr
import LeanProofs.Flux.VC.DemoLowerBoundAnyCopy

namespace F

/-- In `[3, 3, 3]` it returns 1 for 3; the first copy is at 0. -/
theorem DemoLowerBoundAnyCopy_proof : DemoLowerBoundAnyCopy := by
  unfold DemoLowerBoundAnyCopy
  rintro ⟨_, _, _, h⟩
  have ⟨h0, h⟩ := h ⟨fun _ => 3, 3⟩ 3 (fun _ _ _ => Int.le_refl _)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨_, _, hk, _, h⟩ := (h 0 3 h0).2 (by decide)
  have r := (h (hk _) (by decide) (by decide)).2 (by decide)
  exact absurd (r.1.2 0 (by decide)) (by decide)

end F
