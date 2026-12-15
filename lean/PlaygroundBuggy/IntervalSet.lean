import Aeneas
import PlaygroundBuggy.Funs
open Aeneas Aeneas.Std Result ControlFlow

/-! # The `IntervalSet` bug

This file is EXPECTED TO FAIL: `lake build PlaygroundBuggy` shows one error,
at the `scalar_tac` marked ✗.

The merge loop of `insert_range` (`demo/src/interval_set.rs`) stops at the
first range that does not start before `b`. The proof of the fixed version
(`Playground/IntervalSet.lean`, `insert_range_loop0.spec`) needs more from the
loop exit: that the next range starts *after* `b`, so the merged range does not
touch it. That is the fact that keeps neighbouring ranges apart, and so the
invariant `Valid`. Here only that part of the loop spec is stated; the rest is
as in the fixed version.
-/

namespace playground_buggy
open interval_set

instance : Inhabited Range := ⟨⟨0#u32, 0#u32⟩⟩

theorem IntervalSet.insert_range_loop0.spec (self : IntervalSet) (b lo hi : U32) (j : Usize)
    (hj : j.val ≤ self.ranges.val.length) :
    IntervalSet.insert_range_loop0 self b lo hi j ⦃ r =>
      r.2.2.2.val < self.ranges.val.length → b.val < self.ranges.val[r.2.2.2.val]!.lo.val ⦄ := by
  unfold IntervalSet.insert_range_loop0
  apply loop.spec_decr_nat (fun p => self.ranges.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ self.ranges.val.length) _ _ _ ?_ hj
  rintro ⟨lo, hi, j⟩ hj
  simp only at hj
  unfold IntervalSet.insert_range_loop0.body
  step*
  all_goals try (split_ifs <;> step*)
  all_goals simp only [← getElem!_pos] at *
  all_goals subst_vars
  all_goals first
    -- Continue: j grew, and stays in bounds.
    | (constructor <;> scalar_tac)
    -- Exit at the end of the list: nothing to show.
    | exact fun h => absurd h (by scalar_tac)
    -- Exit at range j: it must start after b.
    | (intro _; scalar_tac) -- ✗ false when range j starts exactly at b, e.g. [5, 10) then [0, 5)

end playground_buggy
