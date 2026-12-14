import PlaygroundBuggy.Funs
import Playground.Spec
open Aeneas Aeneas.Std Result ControlFlow

/-! # The proof attempt that found the bugs

This file is EXPECTED TO FAIL: `lake build PlaygroundBuggy` (or
`make demo`) shows one error per bug.

It states the same specs as `Playground/Spec.lean` (it reuses its
definitions) for the pre-proof Rust code in `demo/src/lib.rs`, and follows the
same proof. At each `scalar_tac` marked ✗, Lean asks for a fact that is false
for some input. The comment next to it gives that input; `cargo run --example
counterexamples` in `demo/` runs them against the Rust code.
-/

namespace playground_buggy
open playground (isqrt_inv Sorted IsLowerBound lower_bound_inv)

theorem isqrt_loop.spec (n lo hi : U32) (h : isqrt_inv n.val lo.val hi.val) :
    isqrt_loop n lo hi ⦃ r => r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) ⦄ := by
  unfold isqrt_loop
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val)
    (fun p => isqrt_inv n.val p.1.val p.2.val) _ _ _ ?_ h
  rintro ⟨lo, hi⟩ ⟨hle, hlo, hhi⟩
  simp only at hle hlo hhi
  unfold isqrt_loop.body
  simp only [step_simps]
  spec_split
  · let* ⟨ i, i_post, i_post1 ⟩ ← U32.sub_spec
    -- `hi - lo + 1` must not overflow: `hi - lo + 1 ≤ U32.max`.
    let* ⟨ i1, i1_post ⟩ ← U32.add_spec
    · scalar_tac -- ✗ false for n = u32::MAX: first iteration has lo = 0, hi = n
    let* ⟨ i2, i2_post ⟩ ← U32.div_spec
    let* ⟨ mid, mid_post ⟩ ← U32.add_spec
    -- `mid * mid` must not overflow: `mid * mid ≤ U32.max`.
    let* ⟨ i3, i3_post ⟩ ← U32.mul_spec
    · scalar_tac -- ✗ false once mid > 65535, e.g. n = 131072 (first mid = 65536)
    -- With both overflows ruled out, the rest would go through as in the
    -- fixed version; it is not the point here.
    all_goals sorry
  · sorry

-- The loop is unchanged from the fixed version, and so is its proof.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem lower_bound_loop.spec (a : Slice U32) (x : U32) (hs : Sorted a.val) (lo hi : Usize)
    (h : lower_bound_inv a.val x lo.val hi.val) :
    lower_bound_loop a x lo hi ⦃ r => IsLowerBound a.val x r.val ⦄ := by
  unfold lower_bound_loop
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val)
    (fun p => lower_bound_inv a.val x p.1.val p.2.val) _ _ _ ?_ h
  clear h
  rintro ⟨lo, hi⟩ hinv
  simp only [lower_bound_inv] at hinv
  unfold lower_bound_loop.body
  -- `step*` walks the loop body, proves every arithmetic operation and
  -- index in bounds, and leaves the postcondition of each path: "invariant
  -- holds again and `hi - lo` shrank" for `continue`, "the result is a
  -- lower bound" for the exit.
  step*
  -- Split each one into its parts, written with `l[i]!` throughout…
  all_goals
    simp only [lower_bound_inv, IsLowerBound, Sorted, ← getElem!_pos] at *
    split_conjs
  -- …and close every part the same way: arithmetic, or sortedness applied
  -- at `mid`. The proof does not follow the branches of the code, so a
  -- change to the code fails here only on a part that is no longer true.
  all_goals first
    | scalar_tac
    | grind
    | (intro i hi; have := hs i mid.val; grind)
    | fail "lower_bound: no proof for this part of the loop invariant"

theorem lower_bound.spec (a : Slice U32) (x : U32) (hs : Sorted a.val) :
    lower_bound a x ⦃ r => IsLowerBound a.val x r.val ⦄ := by
  unfold lower_bound
  -- `a.len() - 1` must not underflow: `1 ≤ a.len()`.
  let* ⟨ hi, hi_post, hi_post1 ⟩ ← Usize.sub_spec
  · scalar_tac -- ✗ false for the empty slice
  apply lower_bound_loop.spec a x hs
  refine ⟨by simp, by scalar_tac, by simp, ?_⟩
  -- The invariant says every element from `hi` on is `≥ x`. With
  -- `hi = len - 1`, that claims the last element is `≥ x`, which nothing
  -- guarantees.
  intro i h1 h2
  scalar_tac -- ✗ false when x > every element, e.g. a = [1, 3, 5], x = 9

end playground_buggy
