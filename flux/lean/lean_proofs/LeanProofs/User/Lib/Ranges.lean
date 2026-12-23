import LeanProofs.User.Lib.Arr
import LeanProofs.Flux.Fun.Valid
import LeanProofs.Flux.Fun.Mem
import LeanProofs.Flux.Fun.FirstEnding
import LeanProofs.Flux.Fun.FirstStarting
import LeanProofs.Flux.Fun.Merged
import LeanProofs.Flux.Fun.Spliced
import LeanProofs.Flux.Fun.Trimmed

namespace F

variable {s m o : Arr IntervalSetRange} {n c l i j a b x : Int}

/-- In a valid set, every range ends before any later one starts. -/
theorem valid.hi_lt_lo (hv : valid s n) (h0 : 0 ≤ i) (hij : i < j) (hn : j < n) :
    hi s i < lo s j := by
  obtain ⟨d, rfl⟩ : ∃ d : Nat, j = i + 1 + d := ⟨(j - i - 1).toNat, by omega⟩
  induction d with
  | zero => simpa using hv.2 i (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hv.1 (i + 1 + d) (by omega)
    have h3 := hv.2 (i + 1 + d) (by omega)
    rw [show i + 1 + ((d + 1 : Nat) : Int) = i + 1 + d + 1 by omega]
    omega

/-- Only range `i` can hold `x`: earlier ones end before `x`, later ones start after it. -/
theorem valid.mem_iff (hv : valid s n) (hi : first_ending s n x i) :
    mem s n x ↔ i < n ∧ lo s i ≤ x ∧ x < F.hi s i := by
  obtain ⟨⟨_, hb⟩, ha⟩ := hi
  constructor
  · rintro ⟨k, ⟨_, _⟩, _⟩
    rcases Int.lt_trichotomy k i with h | rfl | h
    · have := hb k (by omega); omega
    · omega
    · have := hv.hi_lt_lo (by omega) h (by omega)
      have := ha i (by omega); omega
  · rintro ⟨_, _, _⟩; exact ⟨i, by omega⟩

/-- `x` is in one of the ranges `i..j`. -/
def MemIn (s : Arr IntervalSetRange) (i j x : Int) : Prop := ∃ k, i ≤ k ∧ k < j ∧ lo s k ≤ x ∧ x < hi s k

theorem mem_iff_memIn : mem s n x ↔ MemIn s 0 n x :=
  ⟨fun ⟨k, _⟩ => ⟨k, by omega⟩, fun ⟨k, _⟩ => ⟨k, by omega⟩⟩

theorem MemIn.succ (hij : i ≤ j) :
    MemIn s i (j + 1) x ↔ MemIn s i j x ∨ (lo s j ≤ x ∧ x < hi s j) := by
  constructor
  · rintro ⟨k, _, _, h⟩
    by_cases e : k = j
    · exact .inr (e ▸ h)
    · exact .inl ⟨k, by omega, by omega, h⟩
  · rintro (⟨k, _⟩ | h)
    · exact ⟨k, by omega⟩
    · exact ⟨j, by omega, by omega, h⟩

theorem MemIn.empty (h : j ≤ i) : ¬ MemIn s i j x := fun ⟨_, _⟩ => by omega

theorem MemIn.split (h0 : 0 ≤ i) (hij : i ≤ j) (hn : j ≤ n) :
    MemIn s 0 n x ↔ MemIn s 0 i x ∨ MemIn s i j x ∨ MemIn s j n x := by
  constructor
  · rintro ⟨k, _⟩
    by_cases k < i
    · exact .inl ⟨k, by omega⟩
    by_cases k < j
    · exact .inr (.inl ⟨k, by omega⟩)
    · exact .inr (.inr ⟨k, by omega⟩)
  · rintro (⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩) <;> exact ⟨k, by omega⟩

/-- Where each range of `o`, which is `s[..i]`, `m`, `s[j..]`, comes from. -/
theorem spliced.at (h : spliced s n i m c j o l) {p : Int} (h0 : 0 ≤ p) (hp : p < l) :
    (p < i ∧ get o p = get s p) ∨ (i ≤ p ∧ p < i + c ∧ get o p = get m (p - i)) ∨
    (i + c ≤ p ∧ get o p = get s (p - i - c + j)) := by
  obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := h
  by_cases p < i
  · exact .inl ⟨by omega, h1 p (by omega)⟩
  by_cases p < i + c
  · have := h2 (p - i) (by omega)
    rw [show i + (p - i) = p by omega] at this
    exact .inr (.inl ⟨by omega, by omega, this⟩)
  · have := h3 (p - i - c + j) (by omega)
    rw [show i + c + (p - i - c + j - j) = p by omega] at this
    exact .inr (.inr ⟨by omega, this⟩)

theorem spliced.mem (h : spliced s n i m c j o l) (h0 : 0 ≤ i) (hc : 0 ≤ c) (hn : j ≤ n) :
    mem o l x ↔ MemIn s 0 i x ∨ MemIn m 0 c x ∨ MemIn s j n x := by
  rw [mem_iff_memIn]
  have hl := h.1.1.1
  constructor
  · rintro ⟨p, h0, hp, hx⟩
    unfold lo hi at hx
    rcases h.at h0 hp with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] at hx
    · exact .inl ⟨p, by omega, by omega, hx⟩
    · exact .inr (.inl ⟨p - i, by omega, by omega, hx⟩)
    · exact .inr (.inr ⟨p - i - c + j, by omega, by omega, hx⟩)
  · rintro (⟨p, _, _, hx⟩ | ⟨p, _, _, hx⟩ | ⟨p, _, _, hx⟩)
    · exact ⟨p, by omega, by omega, by unfold lo hi; rw [h.1.1.2 p (by omega)]; exact hx⟩
    · exact ⟨i + p, by omega, by omega, by unfold lo hi; rw [h.1.2 p (by omega)]; exact hx⟩
    · exact ⟨i + c + (p - j), by omega, by omega, by unfold lo hi; rw [h.2 p (by omega)]; exact hx⟩

/-- Replacing the ranges `i..j` by `m` keeps the set valid, if `m` is and
fits between its neighbours. -/
theorem spliced.valid (h : spliced s n i m c j o l) (hv : valid s n) (hm : F.valid m c)
    (h0 : 0 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) (hc : 0 ≤ c)
    (hl : 0 < i → 0 < c → hi s (i - 1) < lo m 0)
    (hr : 0 < c → j < n → hi m (c - 1) < lo s j)
    (he : c = 0 → 0 < i → j < n → hi s (i - 1) < lo s j) : F.valid o l := by
  have hlen := h.1.1.1
  constructor
  · intro p _
    rcases h.at (p := p) (by omega) (by omega) with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
      unfold lo hi <;> rw [e]
    · exact hv.1 _ (by omega)
    · exact hm.1 _ (by omega)
    · exact hv.1 _ (by omega)
  · intro p _
    rcases h.at (p := p) (by omega) (by omega) with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
      rcases h.at (p := p + 1) (by omega) (by omega) with ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ <;>
      unfold lo hi <;> rw [e, e'] <;> try omega
    · exact hv.2 p (by omega)
    · have := hl (by omega) (by omega)
      rwa [show i - 1 = p by omega, show (0 : Int) = p + 1 - i by omega] at this
    · have := he (by omega) (by omega) (by omega)
      rwa [show i - 1 = p by omega, show j = p + 1 - i - c + j by omega] at this
    · have := hm.2 (p - i) (by omega)
      rwa [show p - i + 1 = p + 1 - i by omega] at this
    · have := hr (by omega) (by omega)
      rwa [show c - 1 = p - i by omega, show j = p + 1 - i - c + j by omega] at this
    · have := hv.2 (p - i - c + j) (by omega)
      rwa [show p - i - c + j + 1 = p + 1 - i - c + j by omega] at this

end F
