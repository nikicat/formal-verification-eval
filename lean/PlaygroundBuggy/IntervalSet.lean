import Aeneas
import PlaygroundBuggy.Funs
import Playground.IntervalSet
open Aeneas Aeneas.Std Result ControlFlow

/-! # The `IntervalSet` bug

This file is EXPECTED TO FAIL: `lake build PlaygroundBuggy` shows one error,
at the `order` marked ✗.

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
open playground (LawfulOrd)

variable {T : Type} [LinearOrder T] [Inhabited T]

instance : Inhabited (Range T) := ⟨⟨default, default⟩⟩

theorem IntervalSet.insert_range_loop0.spec (ord : core.cmp.Ord T) (cp : core.marker.Copy T)
    (ho : LawfulOrd ord) (self : IntervalSet T) (b lo hi : T) (j : Usize)
    (hj : j.val ≤ self.ranges.val.length) :
    IntervalSet.insert_range_loop0 ord cp self b lo hi j ⦃ r =>
      r.2.2.2.val < self.ranges.val.length → b < self.ranges.val[r.2.2.2.val]!.lo ⦄ := by
  unfold IntervalSet.insert_range_loop0
  apply loop.spec_decr_nat (fun p => self.ranges.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ self.ranges.val.length) _ _ _ ?_ hj
  rintro ⟨lo, hi, j⟩ hj
  simp only at hj
  unfold IntervalSet.insert_range_loop0.body
  simp only [ho.lt, ho.gt]
  step*
  all_goals try (split_ifs <;> step*)
  all_goals simp only [← getElem!_pos, decide_eq_true_eq] at *
  all_goals subst_vars
  all_goals first
    -- Continue: j grew, and stays in bounds.
    | (constructor <;> scalar_tac)
    -- Exit at the end of the list: nothing to show.
    | exact fun h => absurd h (by scalar_tac)
    -- Exit at range j: it must start after b.
    | (intro _; first | order | fail "order failed to prove the goal below") -- ✗ false when range j starts exactly at b, e.g. [5, 10) then [0, 5)

end playground_buggy
