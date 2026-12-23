import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetFirstEndingAtOrAfter

namespace F

/-- Before `l` every range ends before `x`, from `h` on at `x` or after. -/
def Between (s : Arr IntervalSetRange) (n x l h : Int) : Prop :=
  0 ≤ l ∧ l ≤ h ∧ h ≤ n ∧
  (∀ i, 0 ≤ i ∧ i < l → hi s i < x) ∧ (∀ i, h ≤ i ∧ i < n → x ≤ hi s i)

variable {s : Arr IntervalSetRange} {n x l h m : Int}

theorem Between.left (b : Between s n x l h) (hv : valid s n) (h1 : l ≤ m) (h2 : m < h)
    (hm : ¬ hi s m < x) : Between s n x l m := by
  obtain ⟨_, _, _, hl, _⟩ := b
  refine ⟨by omega, by omega, by omega, hl, fun i _ => ?_⟩
  by_cases e : i = m
  · subst e; omega
  · have := hv.hi_lt_lo (i := m) (j := i) (by omega) (by omega) (by omega)
    have := hv.1 i (by omega); omega

theorem Between.right (b : Between s n x l h) (hv : valid s n) (h1 : l ≤ m) (h2 : m < h)
    (hm : hi s m < x) : Between s n x (m + 1) h := by
  obtain ⟨_, _, _, _, hr⟩ := b
  refine ⟨by omega, by omega, by omega, fun i _ => ?_, hr⟩
  by_cases e : i = m
  · subst e; omega
  · have := hv.hi_lt_lo (i := i) (j := m) (by omega) (by omega) (by omega)
    have := hv.1 m (by omega); omega

theorem IntervalSetIntervalSetFirstEndingAtOrAfter_proof : IntervalSetIntervalSetFirstEndingAtOrAfter := by
  unfold IntervalSetIntervalSetFirstEndingAtOrAfter
  refine ⟨fun l h s n x => Between s n x l h, fun _ _ _ _ _ _ _ => True,
    fun l h s n x _ _ => Between s n x l h, ?_⟩
  intro s x hv _ _ _ _ _
  refine ⟨⟨by omega, by omega, by omega, fun i _ => by omega, fun i _ => by omega⟩, fun l h b => ?_⟩
  have ⟨h0, _, hn, hl, hr⟩ := b
  refine ⟨fun _ => ⟨⟨by omega, hl⟩, fun i _ => hr i (by omega)⟩, fun _ => ?_⟩
  have h1 : l ≤ l + (h - l) / 2 := by omega
  have h2 : l + (h - l) / 2 < h := by omega
  generalize l + (h - l) / 2 = m at *
  exact ⟨by omega, by omega, fun _ => trivial, by omega, fun _ _ _ _ _ =>
    ⟨b.left hv h1 h2, fun hm => ⟨by omega, b.right hv h1 h2 hm⟩, fun _ _ b => b⟩⟩

end F
