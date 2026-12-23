import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetContains

namespace F

theorem IntervalSetIntervalSetContains_proof : IntervalSetIntervalSetContains := by
  unfold IntervalSetIntervalSetContains
  refine ⟨fun s n x i => ¬ (i < n ∧ lo s i ≤ x), fun _ _ _ _ _ _ => True,
    fun _ _ _ _ _ _ => True, ?_⟩
  intro s x hv _ _ i hi _ _ _ _ _
  have hm := hv.mem_iff hi
  refine ⟨fun h => by omega, fun h => ⟨fun _ => trivial, fun _ _ _ _ _ =>
    ⟨fun h' h'' => h' h''.2, fun h' => ⟨fun _ => trivial, fun _ => ?_⟩⟩⟩, fun h => ?_⟩
  · exact propext ⟨fun h'' => hm.2 ⟨h, h', h''⟩, fun h'' => (hm.1 h'').2.2⟩
  · exact propext ⟨False.elim, fun h' => h ⟨(hm.1 h').1, (hm.1 h').2.1⟩⟩

end F
