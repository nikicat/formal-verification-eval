import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetNew

namespace F

theorem IntervalSetIntervalSetNew_proof : IntervalSetIntervalSetNew := by
  unfold IntervalSetIntervalSetNew
  rintro v h _
  exact ⟨⟨fun i _ => by omega, fun i _ => by omega⟩, fun x ⟨i, _⟩ => by omega⟩

end F
