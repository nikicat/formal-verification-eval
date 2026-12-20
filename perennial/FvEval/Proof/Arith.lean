/-
Proofs of `go/arith` (Barrett and Montgomery reduction), about goose's
translation in `FvEval/Code`. The specs are those of the Gobra contracts in
`go/arith/`: `Reduce` returns `x mod q` (Barrett), and `t·2⁻³² mod q`
(Montgomery). Core Lean only: `omega` for linear arithmetic, `grind` for ring
identities, and the nonlinear inequalities by hand.
-/
module

public import FvEval.GeneratedProof.github_com.nikicat.formal_verification_eval.go.arith

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.nikicat.formal_verification_eval.go.arith

/-! ## Barrett -/

/-- `NewBarrett`'s invariant: `q > 1` and `m = ⌊2³² / q⌋`. -/
def BarrettInv (q m : Nat) : Prop := 1 < q ∧ m * q ≤ 2 ^ 32 ∧ 2 ^ 32 < (m + 1) * q

/-- `x % q` from a quotient `k` and a remainder `r < q`. -/
theorem mod_of_eq {x r k q : Nat} (h : x = r + k * q) (hr : r < q) : x % q = r := by
  subst h; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Barrett's estimate `d = ⌊x·m / 2³²⌋` of `x / q` is off by at most one. -/
theorem barrett_bounds {x m q : Nat} (hb : BarrettInv q m) (hx : x < 2 ^ 32) :
    x * m / 2 ^ 32 * q ≤ x ∧ x - x * m / 2 ^ 32 * q < 2 * q := by
  obtain ⟨hq, hmq, hmq'⟩ := hb
  generalize hd : x * m / 2 ^ 32 = d
  have hdm := Nat.div_add_mod (x * m) (2 ^ 32)
  have hml := Nat.mod_lt (x * m) (show 0 < 2 ^ 32 by decide)
  rw [hd] at hdm
  generalize he : x * m % 2 ^ 32 = e at hdm hml
  -- lower: d·q·2³² = (d·2³²)·q ≤ x·m·q = x·(m·q) ≤ x·2³²
  have h1 := Nat.mul_le_mul_right q (show 2 ^ 32 * d ≤ x * m by omega)
  have h2 := Nat.mul_le_mul_left x hmq
  have hlow : d * q * 2 ^ 32 ≤ x * 2 ^ 32 := by grind
  have hle : d * q ≤ x := Nat.le_of_mul_le_mul_right hlow (by decide)
  refine ⟨hle, ?_⟩
  -- upper: with f = 2³² - m·q < q, (x - d·q)·2³² = e·q + x·f < 2·q·2³²
  obtain ⟨f, hf⟩ : ∃ f, m * q + f = 2 ^ 32 := ⟨2 ^ 32 - m * q, by omega⟩
  have hfq : f < q := by
    have : (m + 1) * q = m * q + q := Nat.succ_mul m q
    omega
  obtain ⟨r, hr⟩ : ∃ r, x = d * q + r := ⟨x - d * q, by omega⟩
  have hid : r * 2 ^ 32 = e * q + x * f := by
    subst hr
    have : (d * q + r) * (m * q + f) = (2 ^ 32 * d + e) * q + (d * q + r) * f := by
      rw [hf]; grind
    grind
  have h3 : e * q < 2 ^ 32 * q := Nat.mul_lt_mul_of_pos_right hml (by omega)
  have h4 : x * f ≤ 2 ^ 32 * q := Nat.mul_le_mul (by omega) (by omega)
  have : r * 2 ^ 32 < 2 * q * 2 ^ 32 := by grind
  have := Nat.lt_of_mul_lt_mul_right this
  omega

/-- `Reduce`'s quotient, `⌊x·m / 2³²⌋`, computed in `uint64` and truncated to
`uint32`, without overflow. -/
theorem barrett_quot (x : w32) (m : w64) (hm : uint.nat m ≤ 2 ^ 31) :
    uint.nat (W32 (uint.Z (W64 (uint.Z x) * m / W64 4294967296))) =
      uint.nat x * uint.nat m / 2 ^ 32 := by
  have hx : uint.nat x ≤ 2 ^ 32 - 1 := by word
  have hp : uint.nat x * uint.nat m < 2 ^ 63 := by
    have := Nat.mul_le_mul hx hm; omega
  have h0 : uint.nat (W64 (uint.Z x)) = uint.nat x := by word
  have h1 : uint.nat (W64 (uint.Z x) * m) = uint.nat x * uint.nat m := by
    rw [show uint.nat (W64 (uint.Z x) * m) = uint.nat (W64 (uint.Z x)) * uint.nat m % 2 ^ 64
      from BitVec.toNat_mul _ _, h0]
    exact Nat.mod_eq_of_lt (by omega)
  generalize W64 (uint.Z x) * m = y at *
  rw [← h1]
  have : uint.nat y < 2 ^ 63 := by omega
  word

theorem sub_mul_nat (x d q : w32) (h : uint.nat d * uint.nat q ≤ uint.nat x) :
    uint.nat (x - d * q) = uint.nat x - uint.nat d * uint.nat q := by
  word

/-- One Newton step: if `N ∣ q·x - 1` and `y ≡ x·(2 - q·x)` modulo `R`, then
`M ∣ q·y - 1` for every `M` dividing both `R` and `N²`. -/
theorem newton_step {q x y N M R : Int} (hN : N ∣ q * x - 1) (hMR : M ∣ R) (hMN : M ∣ N * N)
    (hy : R ∣ y - x * (2 - q * x)) : M ∣ q * y - 1 := by
  obtain ⟨t, ht⟩ := hN
  obtain ⟨k, hk⟩ := hMR
  obtain ⟨u, hu⟩ := hMN
  obtain ⟨s, hs⟩ := hy
  refine ⟨q * k * s - u * t * t, ?_⟩
  have e1 : q * y - 1 = q * (y - x * (2 - q * x)) - (q * x - 1) * (q * x - 1) := by grind
  rw [e1, hs, ht, hk]
  have : N * t * (N * t) = (N * N) * (t * t) := by grind
  rw [this, hu]
  grind

/-- `a % R` and `a` agree modulo `R`, as integers. -/
theorem dvd_natCast_mod (a : Nat) : (4294967296 : Int) ∣ (a : Int) - ((a % 4294967296 : Nat) : Int) :=
  ⟨a / 4294967296, by omega⟩

/-- `newtonStep`'s result is `x·(2 - q·x)` modulo `2³²`. -/
theorem newton_cong (q x : Nat) :
    (4294967296 : Int) ∣ ((x * ((2 + 4294967296 - q * x % 4294967296) % 4294967296) % 4294967296 : Nat) : Int)
      - (x : Int) * (2 - (q : Int) * (x : Int)) := by
  generalize hP : q * x = P
  have hPi : (q : Int) * (x : Int) = (P : Int) := by rw [← hP]; push_cast; rfl
  rw [hPi]
  generalize hv : (2 + 4294967296 - P % 4294967296) % 4294967296 = v
  generalize hY : x * v = Y
  have hYi : (x : Int) * (v : Int) = (Y : Int) := by rw [← hY]; push_cast; rfl
  have h1 := dvd_natCast_mod Y
  obtain ⟨e, he⟩ := h1
  -- v = 2 + R - P % R - R·j, P = P % R + R·d
  have hv' : (v : Int) = 2 - (P : Int) + 4294967296 * (1 + (P / 4294967296 : Nat) - ((2 + 4294967296 - P % 4294967296) / 4294967296 : Nat)) := by
    omega
  refine ⟨x * (1 + (P / 4294967296 : Nat) - ((2 + 4294967296 - P % 4294967296) / 4294967296 : Nat)) - e, ?_⟩
  have : ((Y % 4294967296 : Nat) : Int) = (Y : Int) - 4294967296 * e := by omega
  rw [this, ← hYi, hv']
  grind

/-- An odd square is `1` modulo `8`. -/
theorem odd_sq {q : Nat} (h : q % 2 = 1) : (8 : Int) ∣ (q : Int) * (q : Int) - 1 := by
  obtain ⟨j, hj⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
  subst hj
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · obtain ⟨i, hi⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    subst hi; exact ⟨i * (2 * i + 1), by push_cast; grind⟩
  · obtain ⟨i, hi⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
    subst hi; exact ⟨(2 * i + 1) * (i + 1), by push_cast; grind⟩

/-- `NewMontgomery`'s invariant: `1 < q < 2³¹`, and `q·qinv ≡ -1` modulo `2³²`. -/
def MontInv (q qinv : Nat) : Prop := 1 < q ∧ q < 2 ^ 31 ∧ (q * qinv + 1) % 2 ^ 32 = 0

/-- Negating the inverse: `q·x ≡ 1` gives `q·((2³² - x) mod 2³²) ≡ -1`. -/
theorem negate_inv {q x : Nat} (hx : x < 2 ^ 32) (h : (4294967296 : Int) ∣ (q : Int) * (x : Int) - 1) :
    (q * ((0 + 2 ^ 32 - x) % 2 ^ 32) + 1) % 2 ^ 32 = 0 := by
  generalize hv : (0 + 2 ^ 32 - x) % 2 ^ 32 = v
  obtain ⟨t, ht⟩ := h
  have hvi : (v : Int) = 4294967296 - (x : Int) - 4294967296 * (((0 + 2 ^ 32 - x) / 2 ^ 32 : Nat) : Int) := by
    omega
  have hd : (4294967296 : Int) ∣ ((q * v + 1 : Nat) : Int) := by
    refine ⟨q - t - q * (((0 + 2 ^ 32 - x) / 2 ^ 32 : Nat) : Int), ?_⟩
    rw [Int.natCast_add, Int.natCast_mul, hvi]
    grind
  exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd)

/-- `Reduce`'s arithmetic: with `k = (t mod 2³²)·qinv mod 2³²` and
`s = t + k·q`, `2³²` divides `s`, `s / 2³² < 2q`, and `s ≡ t` modulo `q`. -/
theorem mont_reduce {q qinv t : Nat} (hinv : MontInv q qinv) (ht : t < q * 2 ^ 32) :
    (t + t % 2 ^ 32 * qinv % 2 ^ 32 * q) / 2 ^ 32 * 2 ^ 32 = t + t % 2 ^ 32 * qinv % 2 ^ 32 * q ∧
    (t + t % 2 ^ 32 * qinv % 2 ^ 32 * q) / 2 ^ 32 < 2 * q ∧
    (t + t % 2 ^ 32 * qinv % 2 ^ 32 * q) % q = t % q := by
  obtain ⟨hq1, hq2, hqi⟩ := hinv
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hqi
  generalize hk : t % 2 ^ 32 * qinv % 2 ^ 32 = k
  have hkl : k < 2 ^ 32 := by rw [← hk]; exact Nat.mod_lt _ (by decide)
  -- 2³² ∣ s, in the integers
  have hdiv : (2 ^ 32 : Nat) ∣ t + k * q := by
    have h1 : (t : Int) = ((t % 2 ^ 32 : Nat) : Int) + 4294967296 * ((t / 2 ^ 32 : Nat) : Int) := by omega
    have h2 : ((t % 2 ^ 32 * qinv : Nat) : Int) = (k : Int) + 4294967296 * (((t % 2 ^ 32 * qinv) / 2 ^ 32 : Nat) : Int) := by
      omega
    have h3 : ((q * qinv + 1 : Nat) : Int) = 4294967296 * (c : Int) := by
      rw [hc, Int.natCast_mul]; rfl
    apply Int.natCast_dvd_natCast.mp
    refine ⟨((t % 2 ^ 32 : Nat) : Int) * c + ((t / 2 ^ 32 : Nat) : Int)
      - (((t % 2 ^ 32 * qinv) / 2 ^ 32 : Nat) : Int) * q, ?_⟩
    rw [Int.natCast_mul] at h2
    rw [Int.natCast_add, Int.natCast_mul] at h3
    rw [Int.natCast_add, Int.natCast_mul]
    grind
  refine ⟨Nat.div_mul_cancel hdiv, ?_, ?_⟩
  · have : k * q < 2 ^ 32 * q := Nat.mul_lt_mul_of_pos_right hkl (by omega)
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    grind
  · exact Nat.add_mul_mod_self_right t k q

/-- A word product that does not overflow. -/
theorem u64_mul_nat (a b : w32) :
    uint.nat (W64 (uint.Z a) * W64 (uint.Z b)) = uint.nat a * uint.nat b := by
  have ha : uint.nat a ≤ 2 ^ 32 - 1 := by word
  have hb : uint.nat b ≤ 2 ^ 32 - 1 := by word
  have h0 : uint.nat (W64 (uint.Z a)) = uint.nat a := by word
  have h1 : uint.nat (W64 (uint.Z b)) = uint.nat b := by word
  rw [show uint.nat (W64 (uint.Z a) * W64 (uint.Z b)) =
      uint.nat (W64 (uint.Z a)) * uint.nat (W64 (uint.Z b)) % 2 ^ 64 from BitVec.toNat_mul _ _, h0, h1]
  have := Nat.mul_le_mul ha hb
  exact Nat.mod_eq_of_lt (by omega)

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.arith.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.arith

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

theorem wp_NewBarrett (q : w32) (hq : 1 < uint.nat q) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! NewBarrett)) (Val #q))
    {{ (b : Barrett), RET #b; ⌜b.q' = q ∧ BarrettInv (uint.nat b.q') (uint.nat b.m')⌝ }} := by
  wp_start
  wp_auto
  simp only [show ¬ uint.Z (W64 (uint.Z q)) = 0 by word, ↓reduceIte]
  wp_auto
  iapply HΦ
  ipureintro
  refine ⟨rfl, ?_⟩
  have hm : uint.nat (W64 4294967296 / W64 (uint.Z q)) = 2 ^ 32 / uint.nat q := by
    have h1 : uint.nat (W64 4294967296) = 2 ^ 32 := by word
    have h2 : uint.nat (W64 (uint.Z q)) = uint.nat q := by word
    rw [show uint.nat (W64 4294967296 / W64 (uint.Z q)) = uint.nat (W64 4294967296) / uint.nat (W64 (uint.Z q))
      from BitVec.toNat_udiv, h1, h2]
  show BarrettInv (uint.nat q) (uint.nat (W64 4294967296 / W64 (uint.Z q)))
  rw [hm]
  refine ⟨hq, Nat.div_mul_le_self _ _, ?_⟩
  have h1 := Nat.div_add_mod (2 ^ 32) (uint.nat q)
  have h2 := Nat.mod_lt (2 ^ 32) (show 0 < uint.nat q by omega)
  rw [Nat.succ_mul, Nat.mul_comm]
  omega

theorem wp_Barrett_Reduce (b : Barrett) (x : w32) (hb : BarrettInv (uint.nat b.q') (uint.nat b.m')) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (b @!! Barrett.ty @!! go!"Reduce")) (Val #x))
    {{ (r : w32), RET #r; ⌜uint.nat r = uint.nat x % uint.nat b.q'⌝ }} := by
  wp_start
  wp_auto
  have hx : uint.nat x < 2 ^ 32 := by word
  have hm : uint.nat b.m' ≤ 2 ^ 31 := by
    have := Nat.mul_le_mul_left (uint.nat b.m') (Nat.succ_le_of_lt hb.1); have := hb.2.1; omega
  have hd := barrett_quot x b.m' hm
  obtain ⟨hle, hlt⟩ := barrett_bounds hb hx
  generalize W32 (uint.Z (W64 (uint.Z x) * b.m' / W64 4294967296)) = d at *
  rw [← hd] at hle hlt
  have hr := sub_mul_nat x d b.q' hle
  generalize x - d * b.q' = r at *
  wp_if_destruct
  · have hge : uint.nat b.q' ≤ uint.nat r := by
      first
      | (have := of_decide_eq_true (go.intoVal_inj Hif); word)
      | word
    try wp_auto
    iapply HΦ
    ipureintro
    have : uint.nat (r - b.q') = uint.nat r - uint.nat b.q' := by word
    rw [this]
    symm
    exact mod_of_eq (k := uint.nat d + 1) (by rw [Nat.succ_mul]; omega) (by omega)
  · have hlt' : uint.nat r < uint.nat b.q' := by
      first
      | (have : ¬ uint.Z b.q' ≤ uint.Z r := fun h => Hif (by rw [decide_eq_true h]); word)
      | (apply Nat.lt_of_not_le; intro h; apply Hif; word)
    try (simp only [show ¬ uint.Z b.q' ≤ uint.Z r by word, decide_false, Bool.false_eq_true,
      ↓reduceIte]; wp_auto)
    try wp_auto
    iapply HΦ
    ipureintro
    symm
    exact mod_of_eq (k := uint.nat d) (by omega) hlt'

/-! ## Montgomery -/

theorem wp_mulMod (a b : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (App (Val (@! mulMod)) (Val #a)) (Val #b))
    {{ (r : w32), RET #r; ⌜uint.nat r = uint.nat a * uint.nat b % 2 ^ 32⌝ }} := by
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  have := u64_mul_nat a b
  generalize W64 (uint.Z a) * W64 (uint.Z b) = p at *
  rw [← this]
  word

theorem wp_subMod (a b : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (App (Val (@! subMod)) (Val #a)) (Val #b))
    {{ (r : w32), RET #r; ⌜uint.nat r = (uint.nat a + 2 ^ 32 - uint.nat b) % 2 ^ 32⌝ }} := by
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  word

theorem wp_newtonStep (q x : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (App (Val (@! newtonStep)) (Val #q)) (Val #x))
    {{ (r : w32), RET #r; ⌜uint.nat r =
        uint.nat x * ((2 + 2 ^ 32 - uint.nat q * uint.nat x % 2 ^ 32) % 2 ^ 32) % 2 ^ 32⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_mulMod q x as %w %Hw
  try wp_auto
  wp_apply wp_subMod (W32 2) w as %v %Hv
  try wp_auto
  wp_apply wp_mulMod x v as %r %Hr
  try wp_auto
  iapply HΦ
  ipureintro
  rw [Hr, Hv, Hw]
  simp

/-- The four Newton steps from `x₀ = q`, valid modulo `2³`, then `2⁶`, `2¹²`,
`2²⁴` and `2⁴⁸`, so `2³²`; then `qinv = -x₄`. -/
theorem wp_NewMontgomery (q : w32) (hq1 : 1 < uint.nat q) (hq2 : uint.nat q < 2 ^ 31)
    (hodd : uint.nat q % 2 = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! NewMontgomery)) (Val #q))
    {{ (mo : Montgomery), RET #mo; ⌜mo.q' = q ∧ MontInv (uint.nat mo.q') (uint.nat mo.qinv')⌝ }} := by
  wp_start
  wp_auto
  have H0 := odd_sq hodd
  wp_apply wp_newtonStep q q as %x1 %Hx1
  try wp_auto
  have H1 : (64 : Int) ∣ (uint.nat q : Int) * (uint.nat x1 : Int) - 1 :=
    newton_step (M := 64) (R := 4294967296) H0 ⟨67108864, by decide⟩ ⟨1, by decide⟩ (by rw [Hx1]; exact newton_cong _ _)
  wp_apply wp_newtonStep q x1 as %x2 %Hx2
  try wp_auto
  have H2 : (4096 : Int) ∣ (uint.nat q : Int) * (uint.nat x2 : Int) - 1 :=
    newton_step (M := 4096) (R := 4294967296) H1 ⟨1048576, by decide⟩ ⟨1, by decide⟩ (by rw [Hx2]; exact newton_cong _ _)
  wp_apply wp_newtonStep q x2 as %x3 %Hx3
  try wp_auto
  have H3 : (16777216 : Int) ∣ (uint.nat q : Int) * (uint.nat x3 : Int) - 1 :=
    newton_step (M := 16777216) (R := 4294967296) H2 ⟨256, by decide⟩ ⟨1, by decide⟩ (by rw [Hx3]; exact newton_cong _ _)
  wp_apply wp_newtonStep q x3 as %x4 %Hx4
  try wp_auto
  have H4 : (4294967296 : Int) ∣ (uint.nat q : Int) * (uint.nat x4 : Int) - 1 :=
    newton_step (M := 4294967296) (R := 4294967296) H3 ⟨1, by decide⟩ ⟨65536, by decide⟩ (by rw [Hx4]; exact newton_cong _ _)
  wp_apply wp_subMod (W32 0) x4 as %qinv %Hqinv
  try wp_auto
  iapply HΦ
  ipureintro
  refine ⟨rfl, hq1, hq2, ?_⟩
  show (uint.nat q * uint.nat qinv + 1) % 2 ^ 32 = 0
  rw [Hqinv, show uint.nat (W32 0) = 0 from rfl]
  exact negate_inv (by word) H4

theorem wp_Montgomery_Reduce (mo : Montgomery) (t : w64)
    (hinv : MontInv (uint.nat mo.q') (uint.nat mo.qinv')) (ht : uint.nat t < uint.nat mo.q' * 2 ^ 32) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (mo @!! Montgomery.ty @!! go!"Reduce")) (Val #t))
    {{ (r : w32), RET #r; ⌜uint.nat r < uint.nat mo.q' ∧
        uint.nat r * 2 ^ 32 % uint.nat mo.q' = uint.nat t % uint.nat mo.q'⌝ }} := by
  wp_start
  wp_auto
  have hR : uint.nat (W32 (uint.Z (t % W64 4294967296))) = uint.nat t % 2 ^ 32 := by word
  wp_apply wp_mulMod (W32 (uint.Z (t % W64 4294967296))) mo.qinv' as %k %Hk
  rw [hR] at Hk
  try wp_auto
  obtain ⟨hdv, hlt, hmod⟩ := mont_reduce hinv ht
  rw [← Hk] at hdv hlt hmod
  have hkq := u64_mul_nat k mo.q'
  have hkl : uint.nat k < 2 ^ 32 := by word
  have hkq' : uint.nat k * uint.nat mo.q' < 2 ^ 63 := by
    have := Nat.mul_le_mul (show uint.nat k ≤ 2 ^ 32 - 1 by omega) (Nat.le_of_lt hinv.2.1); omega
  have hs : uint.nat (t + W64 (uint.Z k) * W64 (uint.Z mo.q')) = uint.nat t + uint.nat k * uint.nat mo.q' := by
    have : uint.nat t < 2 ^ 63 := by have := hinv.2.1; omega
    generalize W64 (uint.Z k) * W64 (uint.Z mo.q') = p at *
    rw [← hkq] at hkq' ⊢
    word
  generalize t + W64 (uint.Z k) * W64 (uint.Z mo.q') = s at *
  rw [← hs] at hdv hlt hmod
  have hu : uint.nat (W32 (uint.Z (s / W64 4294967296))) = uint.nat s / 2 ^ 32 := by
    have : uint.nat s / 2 ^ 32 < 2 ^ 32 := by have := hinv.2.1; omega
    word
  generalize W32 (uint.Z (s / W64 4294967296)) = u at *
  rw [← hu] at hlt
  have hsu : uint.nat u * 2 ^ 32 = uint.nat s := by rw [hu]; exact hdv
  wp_if_destruct
  · have hge : uint.nat mo.q' ≤ uint.nat u := by
      first
      | (have := of_decide_eq_true (go.intoVal_inj Hif); word)
      | word
    try wp_auto
    iapply HΦ
    ipureintro
    have hsub : uint.nat (u - mo.q') = uint.nat u - uint.nat mo.q' := by word
    rw [hsub]
    refine ⟨by omega, ?_⟩
    have : (uint.nat u - uint.nat mo.q') * 2 ^ 32 + 2 ^ 32 * uint.nat mo.q' = uint.nat u * 2 ^ 32 := by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right (2 ^ 32) hge; grind
    rw [← hmod, ← hsu, ← this, Nat.add_mul_mod_self_right]
  · have hlt' : uint.nat u < uint.nat mo.q' := by
      first
      | (have : ¬ uint.Z mo.q' ≤ uint.Z u := fun h => Hif (by rw [decide_eq_true h]); word)
      | (apply Nat.lt_of_not_le; intro h; apply Hif; word)
    try (simp only [show ¬ uint.Z mo.q' ≤ uint.Z u by word, decide_false, Bool.false_eq_true,
      ↓reduceIte]; wp_auto)
    try wp_auto
    iapply HΦ
    ipureintro
    refine ⟨hlt', ?_⟩
    rw [← hmod, ← hsu]

end wps

end github_com.nikicat.formal_verification_eval.go.arith

end Perennial
