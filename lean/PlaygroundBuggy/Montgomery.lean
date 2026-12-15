import Aeneas
import Mathlib.Tactic.LinearCombination
import PlaygroundBuggy.Funs
import Playground.Montgomery
open Aeneas Aeneas.Std Result

/-! # The Montgomery bug

This file is EXPECTED TO FAIL: `lake build PlaygroundBuggy` shows one error,
at the `linear_combination` marked ✗.

`Montgomery.new` in `demo/src/montgomery.rs` stops Newton's iteration after
three steps. The proof of the fixed version (`Playground/Montgomery.lean`)
uses that each step squares the error `1 - q·x`, so after four steps it is
`(1 - q²)^16`, which `2³²` divides. After three it is only `(1 - q²)^8`,
which `2³²` need not divide (`q = 3`: `(1 - 9)^8 = 2^24`). Here is the
same proof, on the three-step code.
-/

namespace playground_buggy
open montgomery
open playground (toZ toZ_wrapping_mul toZ_wrapping_sub newton_error_vanishes)

theorem montgomery.Montgomery.new.spec (q : U32) (hodd : q.val % 2 = 1) :
    Montgomery.new q ⦃ b => toZ b.q * toZ b.qinv = -1 ⦄ := by
  unfold Montgomery.new
  step*
  have h := newton_error_vanishes q.val hodd
  subst_vars
  simp only [toZ_wrapping_sub, toZ_wrapping_mul]
  simp only [playground.toZ, UScalar.ofNatCore_val_eq] at *
  first | linear_combination h | fail "linear_combination failed to prove the goal below" -- ✗ false for q = 3

end playground_buggy
