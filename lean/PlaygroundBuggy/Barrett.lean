import Aeneas
open Aeneas Aeneas.Std Result

/-! # The Barrett bug

This file is EXPECTED TO FAIL: `lake build PlaygroundBuggy` shows one error,
at the `nlinarith` marked ✗.

`Barrett.new` in `demo/src/barrett.rs` rounds `m = 2³² / q` up. The proof of
the fixed version (`Playground/Barrett.lean`, `barrett_bound`) shows that the
estimated quotient `⌊x·m / 2³²⌋` is never too big, from `m·q ≤ 2³²`. With
`m` rounded up only `m·q < 2³² + q` holds, and the estimate can be one too
big: then `x - quot·q` underflows. Here is that step of the bound, with the
rounded-up `m`.
-/

namespace playground_buggy

theorem barrett_bound_up (x q : Nat) (hx : x < 2 ^ 32) (hq : 1 < q) :
    x * ((2 ^ 32 + q - 1) / q) / 2 ^ 32 * q ≤ x := by
  have hq0 : 0 < q := by omega
  -- m·q < 2³² + q
  have h1 : (2 ^ 32 + q - 1) / q * q ≤ 2 ^ 32 + q - 1 := Nat.div_mul_le_self _ _
  -- quot·2³² ≤ x·m
  have h3 : x * ((2 ^ 32 + q - 1) / q) / 2 ^ 32 * 2 ^ 32 ≤ x * ((2 ^ 32 + q - 1) / q) :=
    Nat.div_mul_le_self _ _
  generalize (2 ^ 32 + q - 1) / q = m at *
  generalize x * m / 2 ^ 32 = quot at *
  -- quot·q·2³² ≤ x·m·q < x·2³² + x·q: not enough. ✗ false for q = 3329, x = 2 173 836
  have : quot * q * 2 ^ 32 ≤ x * 2 ^ 32 := by
    first | nlinarith | fail "nlinarith failed to prove the goal below"
  exact Nat.le_of_mul_le_mul_right this (by norm_num)

end playground_buggy
