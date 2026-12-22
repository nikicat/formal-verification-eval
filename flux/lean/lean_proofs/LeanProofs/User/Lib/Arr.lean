import LeanProofs.User.Fun.Get
import LeanProofs.User.Fun.Put

namespace F

theorem get_put {t : Type} [Inhabited t] (a : Arr t) (i j : Int) (x : t) :
    get (put a i x) j = if j = i then x else get a j := rfl

end F
