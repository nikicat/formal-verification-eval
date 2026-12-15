import Aeneas
import Playground.Funs
open Aeneas Aeneas.Std Result

namespace playground

/-! # Binary search tree

`contains` walks down with a `&` cursor loop and `insert_at` recurses down
through `&mut` children (`src/bst.rs`). Aeneas turns both into recursive
functions on the subtree; for `insert_at`, the `&mut` borrow becomes a
returned subtree that the caller puts back in place.

Specs: `contains key` is membership, and `insert key` keeps the tree a BST
and adds exactly `key`, returning whether it was new.
-/

open bst

/-- The keys in a tree. -/
def Keys : Option Node → Set Nat
  | none => ∅
  | some (.mk k l r) => insert k.val (Keys l ∪ Keys r)

/-- Every node's key is above all keys on its left and below all on its right. -/
def IsBst : Option Node → Prop
  | none => True
  | some (.mk k l r) => IsBst l ∧ IsBst r ∧ (∀ x ∈ Keys l, x < k.val) ∧ (∀ x ∈ Keys r, k.val < x)

theorem bst.Bst.contains_loop.spec (key : U32) :
    ∀ t : Option Node, IsBst t →
      Bst.contains_loop key t ⦃ b => (b = true ↔ key.val ∈ Keys t) ⦄
  | none, _ => by
    unfold Bst.contains_loop
    simp [Keys]
  | some (.mk k l r), h => by
    obtain ⟨hl, hr, hlt, hgt⟩ : IsBst l ∧ IsBst r ∧ _ ∧ _ := by simpa [IsBst] using h
    unfold Bst.contains_loop
    simp only [Node.key._simpLemma_, Node.left._simpLemma_, Node.right._simpLemma_]
    by_cases h1 : key < k
    · -- Only the left subtree can hold key.
      simp only [h1, ↓reduceIte]
      have h1 : key.val < k.val := by scalar_tac
      refine WP.spec_mono (contains_loop.spec key l hl) fun b hb => ?_
      rw [hb]
      simp only [Keys, Set.mem_insert_iff, Set.mem_union]
      constructor
      · intro h; exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · omega
        · exact h
        · have := hgt _ h; omega
    simp only [h1, ↓reduceIte]
    by_cases h2 : key > k
    · -- Only the right subtree.
      simp only [h2, ↓reduceIte]
      have h2 : k.val < key.val := by scalar_tac
      refine WP.spec_mono (contains_loop.spec key r hr) fun b hb => ?_
      rw [hb]
      simp only [Keys, Set.mem_insert_iff, Set.mem_union]
      constructor
      · intro h; exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · omega
        · have := hlt _ h; omega
        · exact h
    simp only [h2, ↓reduceIte]
    have : key.val = k.val := by scalar_tac
    simp [Keys, this]

theorem bst.Bst.contains.spec (self : Bst) (key : U32) (h : IsBst self.root) :
    Bst.contains self key ⦃ b => (b = true ↔ key.val ∈ Keys self.root) ⦄ :=
  Bst.contains_loop.spec key self.root h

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
    · -- Insert on the left; every key there stays below k.
      simp only [h1, ↓reduceIte]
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
    by_cases h2 : key > k
    · -- Insert on the right; every key there stays above k.
      simp only [h2, ↓reduceIte]
      have h2 : k.val < key.val := by scalar_tac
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
    simp only [h2, ↓reduceIte]
    -- key = k: already there, the tree is unchanged.
    have : key.val = k.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨h, ?_, ?_⟩
    · simp [Keys, this]
    · simp [Keys, this]

theorem bst.Bst.insert.spec (self : Bst) (key : U32) (h : IsBst self.root) :
    Bst.insert self key ⦃ r => IsBst r.2.root ∧ Keys r.2.root = Insert.insert key.val (Keys self.root) ∧
      (r.1 = true ↔ key.val ∉ Keys self.root) ⦄ := by
  unfold Bst.insert
  step with insert_at.spec key self.root h as ⟨b, o, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end playground
