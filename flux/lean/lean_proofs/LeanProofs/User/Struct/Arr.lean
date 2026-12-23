import LeanProofs.Flux.Prelude

namespace F

/-- What a vector holds: a function of the index. -/
def Arr (t0 : Type) [Inhabited t0] : Type := Int → t0
instance (t0 : Type) [Inhabited t0] : Inhabited (Arr t0) := ⟨fun _ => default⟩

end F
