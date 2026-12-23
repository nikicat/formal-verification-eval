import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.DemoMergeNotTouching

namespace F

/-- Adding `[1, 2)` to `[2, 3)` leaves the two side by side. -/
theorem DemoMergeNotTouching_proof : DemoMergeNotTouching := by
  unfold DemoMergeNotTouching
  rintro ⟨_, _, _, _, _, _, h⟩
  have ⟨h0, h⟩ := h ⟨fun _ => ⟨2, 3⟩, 1⟩ 1 2 0
    ⟨⟨fun _ _ => (by decide : (2 : Int) < 3), fun _ h => by dsimp only at h; omega⟩, by decide,
      ⟨by decide, fun _ _ => by omega⟩, fun _ _ => (by decide : (1 : Int) ≤ 3)⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨_, h1, hm⟩ := h _ _ _ h0 (by decide) (by decide)
  have ⟨hk, h1⟩ := h1 (by decide)
  have m := hm ((h1 (hk ⟨2, 3⟩) (by decide) (by decide) (by decide) (by decide)).1 (by decide))
  exact absurd (m.1.2 (by decide)) (by decide)

end F
