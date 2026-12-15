//! The pre-verification version of `../../src/bst.rs`.
//!
//! BUG (wrong result, broken invariant): `insert_at` has no case for a key
//! that is already there. A duplicate goes right, so the tree holds it twice
//! (its right subtree holds a key equal to its own, not greater) and
//! `insert` reports it as new. The test below inserts distinct keys only and
//! passes; the test in `../../src/bst.rs` inserts random keys and finds it.

pub struct Node {
    key: u32,
    left: Option<Box<Node>>,
    right: Option<Box<Node>>,
}

pub struct Bst {
    root: Option<Box<Node>>,
}

impl Bst {
    pub fn new() -> Bst {
        Bst { root: None }
    }

    /// Whether `key` is in the tree.
    pub fn contains(&self, key: u32) -> bool {
        let mut cur = &self.root;
        while let Some(node) = cur {
            if key < node.key {
                cur = &node.left;
            } else if key > node.key {
                cur = &node.right;
            } else {
                return true;
            }
        }
        false
    }

    /// Adds `key`; returns whether it was new.
    pub fn insert(&mut self, key: u32) -> bool {
        insert_at(&mut self.root, key)
    }
}

/// Adds `key` to the subtree `*cur`; returns whether it was new.
fn insert_at(cur: &mut Option<Box<Node>>, key: u32) -> bool {
    match cur {
        None => {
            *cur = Some(Box::new(Node { key, left: None, right: None }));
            true
        }
        Some(node) => {
            // BUG: no `key == node.key` case.
            if key < node.key {
                insert_at(&mut node.left, key)
            } else {
                insert_at(&mut node.right, key)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinct_keys() {
        let mut t = Bst::new();
        for k in [5, 2, 8, 1, 9, 3] {
            assert!(t.insert(k));
        }
        for k in 0..12 {
            assert_eq!(t.contains(k), [5, 2, 8, 1, 9, 3].contains(&k));
        }
    }
}
