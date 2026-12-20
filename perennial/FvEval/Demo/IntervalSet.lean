/-
The planted bug of `go/demo/intervalset` (`InsertRange` merges only the
ranges with `Lo < b`, not `Lo <= b`), against `FvEval/Proof/IntervalSet.lean`.
EXPECTED TO FAIL, once.

The planted `InsertRange` is written differently from `go/intervalset`'s
(a linear scan and `append` instead of a binary search and copy loops), so
its heap proof is not redone here. The fixed proof rests on the pure theorem
`merge_correct`, whose hypothesis `hend` is the merge loop's exit condition,
`b < rs[j].Lo`; the planted loop exits with `b <= rs[j].Lo`. The attempt
below is the step of `merge_correct` that uses `hend`, with the planted
exit condition; `counterexample` shows the result is then invalid.
-/
module
public import FvEval.Proof.IntervalSet

@[expose] public section
noncomputable section
namespace Perennial
namespace github_com.nikicat.formal_verification_eval.go.intervalset

variable [GooseExts]

/-- Bug 4: with the planted exit condition, the merged range need not end
before the first range kept after it, which `Valid` needs. -/
theorem merge_end_planted {rs : List Range} (hv : Valid rs) {b hi : w32} {i j : Nat}
    (hhi' : hi = b ∨ (i < j ∧ ∃ q, rs[j - 1]? = some q ∧ q.Hi' = hi))
    (hend : ∀ q, rs[j]? = some q → uint.nat b ≤ uint.nat q.Lo') :
    ∀ (s : Range), rs[j]? = some s → uint.nat hi < uint.nat s.Lo' := by
  intro s hs
  rcases hhi' with h | ⟨hlt, q, hq, hqhi⟩
  · subst h
    have := hend s hs
    omega -- ✗ the bug: `rs[j]` may start right at `b`, the merged range's end
  · rw [← hqhi]; exact hv.2 (j - 1) j q s (by omega) hq hs

/-- The planted `InsertRange` of `[0, 5)` into `[5, 10)` keeps both ranges,
side by side: `[0, 5), [5, 10)`, which is not valid. -/
theorem counterexample :
    ¬ Valid [(⟨W32 0, W32 5⟩ : Range), ⟨W32 5, W32 10⟩] := by
  intro hv
  have := hv.2 0 1 ⟨W32 0, W32 5⟩ ⟨W32 5, W32 10⟩ (by decide) rfl rfl
  simp at this

end github_com.nikicat.formal_verification_eval.go.intervalset
end Perennial
