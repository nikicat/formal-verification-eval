import LeanProofs.Flux.Prelude
import LeanProofs.Flux.VC.SortedInsertSorted
import LeanProofs.User.Lib.Arr
open Classical

namespace F

/-- `a` is `old` with `[i, n)` moved one place right; `a[i]` is anything. -/
def Shifted (old a : Arr Int) (n i : Int) : Prop :=
  (∀ j, 0 ≤ j ∧ j < i → get a j = get old j) ∧
  (∀ j, i ≤ j ∧ j < n → get a (j + 1) = get old j)

variable {old a : Arr Int} {n x i p : Int}

theorem Shifted.start : Shifted old (put old n x) n n := by
  constructor <;> intro j _
  · rw [get_put, ite_eq_right (by omega)]
  · omega

theorem Shifted.step (h : Shifted old a n i) (hi : 0 < i) :
    Shifted old (put a i (get a (i - 1))) n (i - 1) := by
  constructor <;> intro j hj <;> rw [get_put]
  · rw [ite_eq_right (by omega)]; exact h.1 j (by omega)
  · split
    · rw [h.1 (i - 1) (by omega)]; congr 1; omega
    · exact h.2 j (by omega)

/-- `x` fills the hole. -/
theorem Shifted.fill (h : Shifted old a n p) :
    inserted old (put a p x) n x p := by
  refine ⟨⟨by simp [get_put], fun j _ => ?_⟩, fun j _ => ?_⟩ <;>
    rw [get_put, ite_eq_right (by omega)]
  · exact h.1 j (by omega)
  · exact h.2 j (by omega)

theorem inserted.sorted (h : inserted old a n x p) (hs : sorted old n) (hp : first_ge old n x p) :
    F.sorted a (n + 1) := by
  obtain ⟨⟨hx, hl⟩, hr⟩ := h
  obtain ⟨⟨_, hlt⟩, hge⟩ := hp
  have at_ : ∀ j, 0 ≤ j → j < n + 1 →
      (j < p ∧ get a j = get old j) ∨ (j = p ∧ get a j = x) ∨
      (p < j ∧ get a j = get old (j - 1)) := by
    intro j _ _
    by_cases j < p
    · exact .inl ⟨‹_›, hl j (by omega)⟩
    by_cases hj : j = p
    · exact .inr (.inl ⟨hj, hj ▸ hx⟩)
    · have := hr (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact .inr (.inr ⟨by omega, this⟩)
  intro i j _
  rcases at_ i (by omega) (by omega) with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;>
    rcases at_ j (by omega) (by omega) with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, e'⟩ <;> rw [e, e']
  all_goals first
    | omega
    | exact hs _ _ (by omega)
    | exact Int.le_of_lt (hlt _ (by omega))
    | exact hge _ (by omega)
    | exact Int.le_trans (Int.le_of_lt (hlt _ (by omega))) (hge _ (by omega))

theorem SortedInsertSorted_proof : SortedInsertSorted := by
  unfold SortedInsertSorted
  refine ⟨fun _ _ _ _ _ => True,
    fun i a len old n _ p => len = n + 1 ∧ p ≤ i ∧ i ≤ n ∧ Shifted old a n i,
    fun _ _ _ _ _ _ _ _ => True, fun _ _ _ _ _ _ _ _ => True, fun _ _ _ _ _ _ _ _ => True, ?_⟩
  intro o x hs _ _ _ p hp _ _
  have hpn := hp.1.1
  refine ⟨fun _ => trivial, trivial, fun _ _ _ => ⟨by omega, ⟨rfl, by omega, by omega, ?_⟩,
    fun _ _ => trivial, ?_⟩⟩
  · simpa using Shifted.start
  rintro i a _ ⟨rfl, _, _, h⟩
  refine ⟨fun _ => ?_, fun _ => ⟨by omega, fun _ _ => trivial, by omega, fun _ _ _ =>
    ⟨fun _ _ => trivial, by omega, trivial, fun _ =>
      ⟨by omega, ⟨rfl, by omega, by omega, h.step (by omega)⟩, fun _ _ => trivial⟩⟩⟩⟩
  obtain rfl : i = p := by omega
  have hf := h.fill (x := x)
  exact ⟨by omega, fun _ => ⟨rfl, hf.sorted hs hp, i, hpn, hf⟩⟩

end F
