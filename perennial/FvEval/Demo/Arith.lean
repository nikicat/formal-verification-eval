/-
The planted bugs of `go/demo/arith.go`, under the specs of
`FvEval/Proof/Arith.lean`. EXPECTED TO FAIL: each attempt follows the fixed
version's proof and fails at the obligation its bug breaks.
`make goose-demo-check` counts the errors.
-/
module
public import FvEval.GeneratedProof.github_com.nikicat.formal_verification_eval.go.demo
public import FvEval.Proof.Sorted
public import FvEval.Proof.Arith

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
namespace github_com.nikicat.formal_verification_eval.go.demo

open github_com.nikicat.formal_verification_eval.go.arith (BarrettInv MontInv u64_mul_nat
  newton_step newton_cong odd_sq negate_inv)

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.nikicat.formal_verification_eval.go.demo.Assumptions]

local notation "pkg" => pkg_id.github_com.nikicat.formal_verification_eval.go.demo

-- Named apart from `FvEval/Demo/Sorted.lean`'s, which this file cannot import:
-- that file fails to build, by design.
instance arith_demo_isPkgInit_inst : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance arith_demo_get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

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

/-- Bug 5 (`NewBarrett`): `m = ⌈2³² / q⌉`, rounded up. Then `m·q` exceeds
`2³²` unless `q` divides it, and `Reduce`'s estimate can be one too large,
so `x - quot·q` wraps. -/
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
  have hm : uint.nat ((W64 4294967296 + W64 (uint.Z q) - W64 1) / W64 (uint.Z q)) =
      (2 ^ 32 + uint.nat q - 1) / uint.nat q := by
    have h1 : uint.nat (W64 4294967296 + W64 (uint.Z q) - W64 1) = 2 ^ 32 + uint.nat q - 1 := by word
    have h2 : uint.nat (W64 (uint.Z q)) = uint.nat q := by word
    rw [show uint.nat ((W64 4294967296 + W64 (uint.Z q) - W64 1) / W64 (uint.Z q)) =
        uint.nat (W64 4294967296 + W64 (uint.Z q) - W64 1) / uint.nat (W64 (uint.Z q))
      from BitVec.toNat_udiv, h1, h2]
  show BarrettInv (uint.nat q) (uint.nat ((W64 4294967296 + W64 (uint.Z q) - W64 1) / W64 (uint.Z q)))
  rw [hm]
  refine ⟨hq, ?_, ?_⟩
  · -- the bug: only `⌈2³²/q⌉·q ≤ 2³² + q - 1` holds
    exact Nat.div_mul_le_self _ _ -- ✗
  · have h1 := Nat.div_add_mod (2 ^ 32 + uint.nat q - 1) (uint.nat q)
    have h2 := Nat.mod_lt (2 ^ 32 + uint.nat q - 1) (show 0 < uint.nat q by omega)
    rw [Nat.succ_mul, Nat.mul_comm]
    omega

/-- Bug 6 (`NewMontgomery`): three Newton steps, so `x₃` is an inverse of `q`
modulo `2²⁴` only, and `qinv = -x₃` is not `-q⁻¹` modulo `2³²`. -/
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
  wp_apply wp_subMod (W32 0) x3 as %qinv %Hqinv
  try wp_auto
  iapply HΦ
  ipureintro
  refine ⟨rfl, hq1, hq2, ?_⟩
  show (uint.nat q * uint.nat qinv + 1) % 2 ^ 32 = 0
  rw [Hqinv, show uint.nat (W32 0) = 0 from rfl]
  -- the bug: `H3` gives `q·x₃ ≡ 1` modulo `2²⁴`, and the negation needs `2³²`
  exact negate_inv (by word) H3 -- ✗

end wps

end github_com.nikicat.formal_verification_eval.go.demo

end Perennial
