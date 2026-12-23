import LeanProofs.User.Struct.Arr

namespace F

def get {t0 : Type} [Inhabited t0] (a : Arr t0) (i : Int) : t0 := a i

end F
