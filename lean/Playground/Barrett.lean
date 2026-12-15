import Aeneas
import Playground.Funs
open Aeneas Aeneas.Std Result

namespace playground

/-! # Barrett reduction

`Barrett.new q` stores `m = ⌊2³² / q⌋`, and `reduce x` estimates the
quotient as `⌊x·m / 2³²⌋`, subtracts, and corrects once. The spec:
`reduce x = x % q` for every `x : u32`, for every `q > 1`.
-/

open barrett

/-- What `new` establishes and `reduce` relies on. -/
def barrett.Barrett.Inv (b : Barrett) : Prop :=
  1 < b.q.val ∧ b.m.val = 2 ^ 32 / b.q.val

/-- The Barrett bound: `x·m` fits in 64 bits, and the estimated quotient is
never too big and at most one too small. -/
theorem barrett_bound (x q : Nat) (hx : x < 2 ^ 32) (hq : 1 < q) :
    x * (2 ^ 32 / q) < 2 ^ 64 ∧
    x * (2 ^ 32 / q) / 2 ^ 32 * q ≤ x ∧
    x < x * (2 ^ 32 / q) / 2 ^ 32 * q + 2 * q := by
  have hq0 : 0 < q := by omega
  -- m·q ≤ 2³² < m·q + q
  have h1 : 2 ^ 32 / q * q ≤ 2 ^ 32 := Nat.div_mul_le_self _ _
  have h2 : 2 ^ 32 < 2 ^ 32 / q * q + q := Nat.lt_div_mul_add hq0
  -- quot·2³² ≤ x·m < quot·2³² + 2³²
  have h3 : x * (2 ^ 32 / q) / 2 ^ 32 * 2 ^ 32 ≤ x * (2 ^ 32 / q) := Nat.div_mul_le_self _ _
  have h4 : x * (2 ^ 32 / q) < x * (2 ^ 32 / q) / 2 ^ 32 * 2 ^ 32 + 2 ^ 32 :=
    Nat.lt_div_mul_add (by norm_num)
  generalize 2 ^ 32 / q = m at *
  generalize x * m / 2 ^ 32 = quot at *
  refine ⟨?_, ?_, ?_⟩
  · have : m ≤ 2 ^ 32 := by nlinarith
    calc x * m ≤ x * 2 ^ 32 := Nat.mul_le_mul_left x this
      _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hx (by norm_num)
      _ = 2 ^ 64 := by norm_num
  · -- quot·q·2³² ≤ x·m·q ≤ x·2³²
    have : quot * q * 2 ^ 32 ≤ x * 2 ^ 32 := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (by norm_num)
  · -- x·2³² < x·m·q + x·q < (quot + 1)·2³²·q + 2³²·q
    have a : x * 2 ^ 32 ≤ x * (m * q + q) := Nat.mul_le_mul_left x h2.le
    have b : x * m * q < (quot * 2 ^ 32 + 2 ^ 32) * q := Nat.mul_lt_mul_of_pos_right h4 hq0
    have c : x * q < 2 ^ 32 * q := Nat.mul_lt_mul_of_pos_right hx hq0
    have : x * 2 ^ 32 < (quot * q + 2 * q) * 2 ^ 32 := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this

/-- `x % q` is `x - k·q` when `k·q ≤ x < k·q + q`. -/
theorem mod_eq_of_bounds {x q k : Nat} (h1 : k * q ≤ x) (h2 : x < k * q + q) :
    x % q = x - k * q := by
  have hd : x / q = k := Nat.div_eq_of_lt_le h1 (by rw [Nat.add_one_mul]; exact h2)
  have := Nat.mod_add_div x q
  rw [hd, Nat.mul_comm] at this
  omega

theorem barrett.Barrett.new.spec (q : U32) (hq : 1 < q.val) :
    Barrett.new q ⦃ b => b.q = q ∧ b.Inv ⦄ := by
  unfold Barrett.new
  step*
  exact ⟨hq, by simp [i1_post, i_post]⟩

theorem barrett.Barrett.reduce.spec (b : Barrett) (hb : b.Inv) (x : U32) :
    Barrett.reduce b x ⦃ r => r.val = x.val % b.q.val ⦄ := by
  obtain ⟨hq, hm⟩ := hb
  obtain ⟨h64, hle, hlt⟩ := barrett_bound x.val b.q.val (by scalar_tac) hq
  rw [← hm] at h64 hle hlt
  generalize hquot : x.val * b.m.val / 2 ^ 32 = quot at hle hlt
  have hquot_le : quot ≤ x.val := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hle
  unfold Barrett.reduce
  step as ⟨ i, hi ⟩
  have hi' : i.val = x.val := by simp [hi]
  step as ⟨ xm, hxm ⟩
  step as ⟨ i1, hi1, _ ⟩
  have hi1' : i1.val = quot := by
    rw [hi1, Nat.shiftRight_eq_div_pow, hxm, hi', ← hquot]
  step as ⟨ q', hq' ⟩
  have hq'' : q'.val = quot := by
    rw [hq', UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; scalar_tac), hi1']
  step*
  all_goals rw [hq''] at i2_post
  · -- One subtraction too few: x / q = quot + 1.
    rename_i r0 _ r0_post _ _
    rw [r_post, r0_post, i2_post, mod_eq_of_bounds (k := quot + 1)] <;> rw [Nat.add_one_mul] <;>
      omega
  · -- Exact: x / q = quot.
    have : r.val < b.q.val := by scalar_tac
    rw [r_post, i2_post, mod_eq_of_bounds (k := quot)] <;> omega

end playground
