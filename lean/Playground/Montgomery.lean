import Aeneas
import Mathlib.Tactic.LinearCombination
import Playground.Funs
open Aeneas Aeneas.Std Result

namespace playground

/-! # Montgomery reduction

`Montgomery.new q` computes `q' = -q⁻¹ mod 2³²` by Newton's iteration on
wrapping `u32` arithmetic, and `reduce t` returns `r < q` with
`r·2³² ≡ t (mod q)`, for `t < q·2³²`.

Wrapping arithmetic is arithmetic in `ZMod (2^32)`: there `new` is four
ring identities, and `reduce`'s divisibility is one. The congruence is
read in `ZMod q`.
-/

open montgomery

/-- A `u32`, as an element of `ZMod (2^32)`. -/
abbrev toZ (x : U32) : ZMod (2 ^ 32) := x.val

theorem U32.size_eq : U32.size = 2 ^ 32 := by simp [U32.size_def, U32.numBits]

theorem toZ_wrapping_mul (a b : U32) : toZ (core.num.U32.wrapping_mul a b) = toZ a * toZ b := by
  simp [toZ, core.num.U32.wrapping_mul_val_eq, U32.size_eq]

theorem toZ_wrapping_sub (a b : U32) : toZ (core.num.U32.wrapping_sub a b) = toZ a - toZ b := by
  have hb : b.val ≤ 4294967296 := by scalar_tac
  simp only [toZ, core.num.U32.wrapping_sub_val_eq, UScalar.size_UScalarTyU32, U32.size_eq,
    ZMod.natCast_mod]
  push_cast [Nat.cast_sub hb]
  ring

/-- What `new` establishes and `reduce` relies on: `q·q' ≡ -1 (mod 2³²)`. -/
def montgomery.Montgomery.Inv (b : Montgomery) : Prop :=
  1 < b.q.val ∧ b.q.val < 2 ^ 31 ∧ toZ b.q * toZ b.qinv = -1

/-- For odd `q`, `2³²` divides `(1 - q²)^16`: `8` divides `1 - q²`. -/
theorem newton_error_vanishes (q : Nat) (hq : q % 2 = 1) :
    ((1 - (q : ZMod (2 ^ 32)) ^ 2) ^ 16) = 0 := by
  have h8 : (8 : ℤ) ∣ 1 - (q : ℤ) ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
    obtain ⟨j, hj⟩ := (Nat.even_mul_succ_self k).two_dvd
    exact ⟨-(j : ℤ), by push_cast; linear_combination (-4 : ℤ) * (by exact_mod_cast hj : (k : ℤ) * (k + 1) = 2 * j)⟩
  have h48 : ((2 : ℤ) ^ 32) ∣ (1 - (q : ℤ) ^ 2) ^ 16 :=
    dvd_trans ⟨2 ^ 16, by norm_num⟩ (pow_dvd_pow_of_dvd h8 16)
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((1 - (q : ℤ) ^ 2) ^ 16) (2 ^ 32)).mpr
    (by exact_mod_cast h48)
  push_cast at this
  exact this

theorem montgomery.Montgomery.new.spec (q : U32) (hodd : q.val % 2 = 1) (h1 : 1 < q.val)
    (h2 : q.val < 2 ^ 31) :
    Montgomery.new q ⦃ b => b.q = q ∧ b.Inv ⦄ := by
  unfold Montgomery.new
  step*
  refine ⟨h1, h2, ?_⟩
  -- Each Newton step squares the error 1 - q·x, so 1 - q·x₄ = (1 - q²)^16 = 0.
  have h := newton_error_vanishes q.val hodd
  simp only [*, toZ_wrapping_sub, toZ_wrapping_mul]
  simp only [toZ, UScalar.ofNatCore_val_eq] at *
  linear_combination h

theorem montgomery.Montgomery.reduce.spec (b : Montgomery) (hb : b.Inv) (t : U64)
    (ht : t.val < b.q.val * 2 ^ 32) :
    Montgomery.reduce b t ⦃ r => r.val < b.q.val ∧ r.val * 2 ^ 32 % b.q.val = t.val % b.q.val ⦄ := by
  obtain ⟨hq1, hq2, hinv⟩ := hb
  unfold Montgomery.reduce
  step*
  all_goals
    have hi : i.val = t.val % 2 ^ 32 := by simp [i_post, UScalar.cast_val_eq, UScalarTy.numBits]
    have hm : m.val = i.val * b.qinv.val % 2 ^ 32 := by
      simp [m_post, core.num.U32.wrapping_mul_val_eq, U32.size_eq]
    have hi1 : i1.val = m.val := by simp [i1_post]
    have hi2 : i2.val = b.q.val := by simp [i2_post]
    have hs : s.val = t.val + m.val * b.q.val := by rw [s_post, i3_post, hi1, hi2]
    -- t + m·q ≡ t + t·q'·q = t·(1 + q·q') ≡ 0 (mod 2³²).
    have hdvd : 2 ^ 32 ∣ s.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [hs, hm, hi]
      simp only [toZ] at hinv
      push_cast [ZMod.natCast_mod]
      linear_combination (t.val : ZMod (2 ^ 32)) * hinv
    -- s < q·2³² + 2³²·q, so u = s / 2³² < 2q.
    have hmq : m.val * b.q.val < 2 ^ 32 * b.q.val :=
      Nat.mul_lt_mul_of_pos_right (by scalar_tac) (by omega)
    have hi4 : i4.val = s.val / 2 ^ 32 := by rw [i4_post, Nat.shiftRight_eq_div_pow]
    have hi4q : i4.val < 2 * b.q.val := by
      rw [hi4, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    have hu : u.val = i4.val := by
      rw [u_post, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)]
    have hus : u.val * 2 ^ 32 = t.val + m.val * b.q.val := by
      rw [hu, hi4, Nat.div_mul_cancel hdvd, hs]
  · -- u ≥ q: r = u - q, and r·2³² + 2³²·q = t + m·q.
    refine ⟨by omega, ?_⟩
    have e : r.val * 2 ^ 32 + 2 ^ 32 * b.q.val = t.val + m.val * b.q.val := by
      rw [← hus, r_post, Nat.sub_mul]; have := Nat.mul_le_mul_right (2 ^ 32) r_post1; omega
    have := congrArg (· % b.q.val) e
    simpa [Nat.add_mul_mod_self_right] using this
  · -- u < q: r = u, and u·2³² = t + m·q.
    refine ⟨by scalar_tac, ?_⟩
    have := congrArg (· % b.q.val) hus
    simpa [Nat.add_mul_mod_self_right] using this

end playground
