import Aeneas
import PlaygroundBuggy.Funs
open Aeneas Aeneas.Std Result

/-! # The binary search tree bug

This file is EXPECTED TO FAIL: `lake build PlaygroundBuggy` shows one error,
at the `scalar_tac` marked ✗.

`insert_at` in `demo/src/bst.rs` has no case for a key already in the tree:
anything not below the node's key goes right. The proof of the fixed version
(`Playground/Bst.lean`) needs `k < key` to keep the right subtree above `k`.
Here only `¬ key < k` holds, which allows `key = k`. Here is the same proof,
on the buggy code.
-/

namespace playground_buggy
open bst

def Keys : Option Node → Set Nat
  | none => ∅
  | some (.mk k l r) => insert k.val (Keys l ∪ Keys r)

def IsBst : Option Node → Prop
  | none => True
  | some (.mk k l r) => IsBst l ∧ IsBst r ∧ (∀ x ∈ Keys l, x < k.val) ∧ (∀ x ∈ Keys r, k.val < x)

theorem bst.insert_at.spec (key : U32) :
    ∀ t : Option Node, IsBst t →
      insert_at t key ⦃ r => IsBst r.2 ∧ Keys r.2 = insert key.val (Keys t) ∧
        (r.1 = true ↔ key.val ∉ Keys t) ⦄
  | none, _ => by
    unfold insert_at
    simp [Keys, IsBst]
  | some (.mk k l r), h => by
    obtain ⟨hl, hr, hlt, hgt⟩ : IsBst l ∧ IsBst r ∧ _ ∧ _ := by simpa [IsBst] using h
    unfold insert_at
    simp only [Node.key._simpLemma_, Node.left._simpLemma_, Node.right._simpLemma_]
    by_cases h1 : key < k
    · simp only [h1, ↓reduceIte]
      have h1 : key.val < k.val := by scalar_tac
      step with insert_at.spec key l hl as ⟨added, l', hbst, hkeys, hadded⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [IsBst]
        refine ⟨hbst, hr, ?_, hgt⟩
        intro x hx
        rw [hkeys] at hx
        rcases hx with rfl | hx
        · exact h1
        · exact hlt x hx
      · simp only [Keys, hkeys]
        ext x; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
      · rw [hadded]; simp only [Keys, Set.mem_insert_iff, Set.mem_union, not_or]
        exact ⟨fun h => ⟨by omega, h, fun h' => by have := hgt _ h'; omega⟩, fun h => h.2.1⟩
    simp only [h1, ↓reduceIte]
    have h2 : k.val < key.val := by scalar_tac -- ✗ false for key = k
    step with insert_at.spec key r hr as ⟨added, r', hbst, hkeys, hadded⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [IsBst]
      refine ⟨hl, hbst, hlt, ?_⟩
      intro x hx
      rw [hkeys] at hx
      rcases hx with rfl | hx
      · exact h2
      · exact hgt x hx
    · simp only [Keys, hkeys]
      ext x; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
    · rw [hadded]; simp only [Keys, Set.mem_insert_iff, Set.mem_union, not_or]
      exact ⟨fun h => ⟨by omega, fun h' => by have := hlt _ h'; omega, h⟩, fun h => h.2.2⟩

end playground_buggy
