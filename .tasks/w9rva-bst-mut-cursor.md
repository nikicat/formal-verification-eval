---
status: todo
tags: [example, lean, verus]
---
# Example: binary search tree with a `&mut` cursor insert

## Goal
Compare how the two tools model ownership. `insert` walks down the tree
holding `&mut Option<Box<Node>>`, the idiomatic loop. Aeneas turns the
borrow into backward functions; Verus reasons with `old`/`final` and
`decreases` on a recursive type. Spec: the tree stays a BST and its key
set gains exactly the new key.

Also record whether Aeneas accepts the loop with a `&mut` borrow as-is, or
needs a recursive rewrite. Either way is a finding.
