import LeanProofs.User.Struct.Arr

namespace F

def put {t0 : Type} [Inhabited t0] (a : Arr t0) (i : Int) (x : t0) : Arr t0 :=
  fun j => if j = i then x else a j

end F
