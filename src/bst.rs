//! A binary search tree of `u32` keys. `contains` walks down with a `&`
//! cursor loop; `insert` recurses down through `&mut` children.
//!
//! # Verification
//!
//! Verus proves `contains` and `insert` against the key set and the BST
//! order (`cargo` erases the `verus!` annotations), and Aeneas extracts the
//! same file for `lean/Playground/Bst.lean`.
//!
//! The idiomatic `insert` is a loop that moves a `&mut` cursor down the tree
//! (`cur = &mut node.left`) and returns early when the key is found. Aeneas
//! translates that loop as is. Verus proves its body but not the
//! postcondition at the early `return`: at a `return` inside a loop it loses
//! the link between a reborrow's final value and the parameter it came from
//! (verus-lang/verus#3731). A loop reshaped to stop at the key and return
//! after it verifies, at about twice the proof text of the recursion used
//! here (see EVALUATION.md).

use vstd::prelude::*;

verus! {

pub struct Node {
    key: u32,
    left: Option<Box<Node>>,
    right: Option<Box<Node>>,
}

/// The keys in a tree.
pub closed spec fn keys(t: Option<Box<Node>>) -> Set<u32>
    decreases t,
{
    match t {
        None => Set::empty(),
        Some(n) => keys(n.left).union(keys(n.right)).insert(n.key),
    }
}

/// Every node's key is above all keys on its left and below all on its right.
pub closed spec fn bst(t: Option<Box<Node>>) -> bool
    decreases t,
{
    match t {
        None => true,
        Some(n) => {
            &&& bst(n.left)
            &&& bst(n.right)
            &&& forall|x: u32| keys(n.left).contains(x) ==> x < n.key
            &&& forall|x: u32| keys(n.right).contains(x) ==> n.key < x
        },
    }
}

pub struct Bst {
    root: Option<Box<Node>>,
}

impl Bst {
    pub closed spec fn wf(self) -> bool {
        bst(self.root)
    }

    pub closed spec fn view(self) -> Set<u32> {
        keys(self.root)
    }

    pub fn new() -> (r: Bst)
        ensures
            r.wf(),
            r@ == Set::<u32>::empty(),
    {
        Bst { root: None }
    }

    /// Whether `key` is in the tree.
    pub fn contains(&self, key: u32) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self@.contains(key),
    {
        let mut cur = &self.root;
        while let Some(node) = cur
            invariant
                bst(*cur),
                self@.contains(key) == keys(*cur).contains(key),
            ensures
                cur.is_none(),
            decreases *cur,
        {
            if key < node.key {
                assert(!keys(node.right).contains(key));
                cur = &node.left;
            } else if key > node.key {
                assert(!keys(node.left).contains(key));
                cur = &node.right;
            } else {
                return true;
            }
        }
        false
    }

    /// Adds `key`; returns whether it was new.
    pub fn insert(&mut self, key: u32) -> (r: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(key),
            r == !old(self)@.contains(key),
    {
        insert_at(&mut self.root, key)
    }
}

/// Adds `key` to the subtree `*cur`; returns whether it was new.
fn insert_at(cur: &mut Option<Box<Node>>, key: u32) -> (r: bool)
    requires
        bst(*old(cur)),
    ensures
        bst(*final(cur)),
        keys(*final(cur)) == keys(*old(cur)).insert(key),
        r == !keys(*old(cur)).contains(key),
    decreases *old(cur),
{
    match cur {
        None => {
            *cur = Some(Box::new(Node { key, left: None, right: None }));
            assert(keys(*cur) =~= Set::empty().insert(key));
            true
        },
        Some(node) => {
            let ghost (k, l, r) = (node.key, node.left, node.right);
            if key < node.key {
                let added = insert_at(&mut node.left, key);
                proof {
                    let n = Node { key: k, left: node.left, right: r };
                    assert(!keys(r).contains(key));
                    assert(keys(Some(Box::new(n))) =~= keys(Some(Box::new(Node { key: k, left: l, right: r }))).insert(key));
                }
                added
            } else if key > node.key {
                let added = insert_at(&mut node.right, key);
                proof {
                    let n = Node { key: k, left: l, right: node.right };
                    assert(!keys(l).contains(key));
                    assert(keys(Some(Box::new(n))) =~= keys(Some(Box::new(Node { key: k, left: l, right: r }))).insert(key));
                }
                added
            } else {
                assert(keys(*cur) =~= keys(*cur).insert(key));
                false
            }
        },
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_btreeset() {
        let mut seed: u32 = 12345;
        let mut next = |m: u32| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            (seed >> 16) % m
        };
        for _ in 0..200 {
            let mut t = Bst::new();
            let mut set = std::collections::BTreeSet::new();
            for _ in 0..40 {
                let k = next(64);
                assert_eq!(t.insert(k), set.insert(k), "insert {k}");
                for x in 0..64 {
                    assert_eq!(t.contains(x), set.contains(&x), "contains {x}");
                }
            }
        }
    }
}
