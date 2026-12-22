import LeanProofs.Flux.Prelude
import LeanProofs.Flux.VC.SortedLowerBound
import LeanProofs.User.Lib.Arr
open Classical

namespace F

/-- Before `lo` everything is `< x`, from `hi` on everything is `>= x`. -/
def Narrowed (a : Arr Int) (n x lo hi : Int) : Prop :=
  0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n ∧
  (∀ i, 0 ≤ i → i < lo → get a i < x) ∧ (∀ i, hi ≤ i → i < n → x ≤ get a i)

variable {a : Arr Int} {n x lo hi m : Int}

theorem Narrowed.left (h : Narrowed a n x lo hi) (hs : sorted a n) (h1 : lo ≤ m) (h2 : m < hi)
    (hv : ¬ get a m < x) : Narrowed a n x lo m := by
  obtain ⟨_, _, _, hl, _⟩ := h
  exact ⟨by omega, by omega, by omega, hl, fun i _ _ => by have := hs m i (by omega); omega⟩

theorem Narrowed.right (h : Narrowed a n x lo hi) (hs : sorted a n) (h1 : lo ≤ m) (h2 : m < hi)
    (hv : get a m < x) : Narrowed a n x (m + 1) hi := by
  obtain ⟨_, _, _, _, hr⟩ := h
  exact ⟨by omega, by omega, by omega, fun i _ _ => by have := hs i m (by omega); omega, hr⟩

theorem Narrowed.done (h : Narrowed a n x lo hi) (hd : ¬ lo < hi) : first_ge a n x lo := by
  obtain ⟨_, _, _, hl, hr⟩ := h
  exact ⟨⟨by omega, fun i _ => hl i (by omega) (by omega)⟩, fun i _ => hr i (by omega) (by omega)⟩

/-- The early exit: `m` holds the first copy of `x`. -/
theorem first_copy (hs : sorted a n) (h1 : 0 ≤ m) (h2 : m < n) (hv : ¬ get a m ≠ x)
    (hp : m = 0 ∨ get a (m - 1) < x) : first_ge a n x m := by
  refine ⟨⟨by omega, fun i _ => ?_⟩, fun i _ => ?_⟩
  · have := hs i (m - 1) (by omega); omega
  · have := hs m i (by omega); omega

theorem SortedLowerBound_proof : SortedLowerBound := by
  unfold SortedLowerBound
  refine ⟨fun lo hi a n x => Narrowed a n x lo hi, fun _ _ _ _ _ _ => True,
    fun _ _ _ _ _ => True, fun _ _ _ _ _ _ => True,
    fun a _ x lo hi => lo + (hi - lo) / 2 = 0 ∨ get a (lo + (hi - lo) / 2 - 1) < x,
    fun lo hi a n x _ _ => Narrowed a n x lo hi, ?_⟩
  intro v x hs _ _ _ _ _
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, fun lo hi h => ⟨h.done, fun hlt => ?_⟩⟩
  have ⟨h0, _, hn, _, _⟩ := h
  have h1 : lo ≤ lo + (hi - lo) / 2 := by omega
  have h2 : lo + (hi - lo) / 2 < hi := by omega
  dsimp only at *
  generalize lo + (hi - lo) / 2 = m at *
  repeat' first
    | omega
    | trivial
    | exact .inl (by omega)
    | exact .inr ‹_›
    | exact first_copy hs (by omega) (by omega) ‹_› ‹_›
    | exact h.left hs h1 h2 (by omega)
    | exact h.right hs h1 h2 (by omega)
    | exact ‹Narrowed _ _ _ _ _›
    | apply And.intro
    | intro _

end F
