import LeanProofs.User.Lib.Arr
import LeanProofs.Flux.VC.ContractInsertBetween

namespace F

theorem ContractInsertBetween_proof : ContractInsertBetween := by
  unfold ContractInsertBetween
  refine ⟨fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, ?_⟩
  intro v h _ _ _
  simp only [h]
  constructor
  · intro i j _; simp only [get_put]; grind
  rintro n ⟨hn, hs, p, hp, ⟨⟨hx, hl⟩, hr⟩⟩ _
  have h01 := hs 0 1 (by omega)
  have h12 := hs 1 2 (by omega)
  simp only [get_put] at hl hr
  have key : get n.elems 0 = 1 ∧ get n.elems 1 = 2 ∧ get n.elems 2 = 3 := by
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · have := hr 0 (by omega); simp at this; omega
    · have := hl 0 (by omega); have := hr 1 (by omega); simp_all
    · have := hl 1 (by omega); simp at this; omega
  exact ⟨fun _ => trivial, by omega, fun _ _ _ => ⟨fun _ => trivial, by omega, fun _ _ _ =>
    ⟨fun _ => trivial, by omega, fun _ _ _ => key⟩⟩⟩

end F
