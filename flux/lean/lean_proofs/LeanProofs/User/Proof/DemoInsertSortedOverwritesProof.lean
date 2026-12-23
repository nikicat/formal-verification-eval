import LeanProofs.User.Lib.Arr
import LeanProofs.Flux.VC.DemoInsertSortedOverwrites

namespace F

/-- Inserting 0 into `[1]` gives `[0, 0]`: the 1 is lost. -/
theorem DemoInsertSortedOverwrites_proof : DemoInsertSortedOverwrites := by
  unfold DemoInsertSortedOverwrites
  rintro ⟨_, _, _, _, _, h⟩
  have ⟨_, _, h⟩ := h ⟨fun _ => 1, 1⟩ 0 (fun _ _ _ => Int.le_refl _)
    (by decide) (by decide) (by decide) 0
    ⟨⟨by decide, fun _ _ => by omega⟩, fun _ _ => (by decide : (0 : Int) ≤ 1)⟩ (by decide) (by decide)
  have ⟨_, h0, _, h⟩ := h (by decide) (by decide) (by decide)
  have ⟨_, h⟩ := (h _ _ _ h0).2.1 (by decide)
  obtain ⟨_, _, p, hp, hi⟩ := h (by decide)
  rcases (by dsimp only at hp; omega : p = 0 ∨ p = 1) with rfl | rfl
  · exact absurd (hi.2 0 (by decide)) (by decide)
  · exact absurd (hi.1.2 0 (by decide)) (by decide)

end F
