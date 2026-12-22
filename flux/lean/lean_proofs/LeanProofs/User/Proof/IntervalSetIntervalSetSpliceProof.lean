import LeanProofs.User.Lib.Ranges
import LeanProofs.Flux.VC.IntervalSetIntervalSetSplice

namespace F

/-- A push writes at the end, and leaves everything before it alone. -/
theorem get_put_lt {a : Arr IntervalSetRange} {i j : Int} {x : IntervalSetRange} (h : j < i) : get (put a i x) j = get a j := by
  rw [get_put, ite_eq_right (by omega)]

theorem get_put_eq {a : Arr IntervalSetRange} {i j : Int} {x : IntervalSetRange} (h : j = i) : get (put a i x) j = x := by
  rw [get_put, ite_eq_left h]

theorem IntervalSetIntervalSetSplice_proof : IntervalSetIntervalSetSplice := by
  unfold IntervalSetIntervalSetSplice
  refine ⟨
    fun o l k i _ s _ _ _ _ _ => 0 ≤ k ∧ k ≤ i ∧ l = k ∧ ∀ p, 0 ≤ p ∧ p < k → get o p = get s p,
    fun o l k i _ s _ m c _ _ _ _ _ => 0 ≤ k ∧ k ≤ c ∧ l = i + k ∧
      (∀ p, 0 ≤ p ∧ p < i → get o p = get s p) ∧ (∀ p, 0 ≤ p ∧ p < k → get o (i + p) = get m p),
    fun o l k i j s n m c _ _ _ _ _ _ _ _ => j ≤ k ∧ k ≤ n ∧ l = i + c + (k - j) ∧
      (∀ p, 0 ≤ p ∧ p < i → get o p = get s p) ∧ (∀ p, 0 ≤ p ∧ p < c → get o (i + p) = get m p) ∧
      (∀ p, j ≤ p ∧ p < k → get o (i + c + (p - j)) = get s p),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True, ?_⟩
  intro i j s m _ _ _ _ _ _ _ o0 _ _
  refine ⟨⟨by omega, by omega, by omega, fun p _ => by omega⟩, ?_⟩
  rintro o1 k1 ⟨_, _, hl1, hs1⟩
  refine ⟨fun _ => ?_, fun _ => ⟨fun _ => trivial, by omega, fun _ _ => ⟨by omega, by omega, by omega, by omega, fun p _ => ?_⟩⟩⟩
  case refine_2 =>
    by_cases e : p = k1
    · rw [get_put_eq (by omega), e]
    · rw [get_put_lt (by omega)]; exact hs1 p (by omega)
  obtain rfl : k1 = i := by omega
  refine ⟨⟨by omega, by omega, by omega, hs1, fun p _ => by omega⟩, ?_⟩
  rintro o2 k2 ⟨_, _, hl2, hs2, hm2⟩ _ _
  refine ⟨fun _ => ?_, fun _ => ⟨fun _ => trivial, fun _ _ => ⟨by omega, by omega, by omega, by omega, fun p _ => ?_, fun p _ => ?_⟩⟩⟩
  case refine_2 => rw [get_put_lt (by omega)]; exact hs2 p (by omega)
  case refine_3 =>
    by_cases e : p = k2
    · rw [get_put_eq (by omega), e]
    · rw [get_put_lt (by omega)]; exact hm2 p (by omega)
  obtain rfl : k2 = m.len := by omega
  refine ⟨⟨by omega, by omega, by omega, hs2, hm2, fun p _ => by omega⟩, ?_⟩
  rintro o3 k3 ⟨_, _, hl3, hs3, hm3, ht3⟩ _ _
  refine ⟨fun _ => ?_, fun _ => ⟨fun _ => trivial, fun _ _ => ⟨by omega, by omega, by omega, by omega, fun p _ => ?_, fun p _ => ?_, fun p _ => ?_⟩⟩⟩
  · obtain rfl : k3 = s.len := by omega
    exact ⟨⟨⟨hl3, hs3⟩, hm3⟩, ht3⟩
  · rw [get_put_lt (by omega)]; exact hs3 p (by omega)
  · rw [get_put_lt (by omega)]; exact hm3 p (by omega)
  · by_cases e : p = k3
    · rw [get_put_eq (by omega), e]
    · rw [get_put_lt (by omega)]; exact ht3 p (by omega)

end F
