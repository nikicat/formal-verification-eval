//! The pre-verification `insert_at` of `demo/src/bst.rs`, which has no case
//! for a key already in the tree, under the contract of `src/bst.rs` and its
//! proof. EXPECTED TO FAIL with one error, at the assertion marked ✗.
use vstd::prelude::*;

verus! {

pub struct Node {
    key: u32,
    left: Option<Box<Node>>,
    right: Option<Box<Node>>,
}

pub closed spec fn keys(t: Option<Box<Node>>) -> Set<u32>
    decreases t,
{
    match t {
        None => Set::empty(),
        Some(n) => keys(n.left).union(keys(n.right)).insert(n.key),
    }
}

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
            } else {
                // The fixed version's proof of this branch starts from k < key.
                assert(k < key);  // ✗ false for key == k
                let added = insert_at(&mut node.right, key);
                proof {
                    let n = Node { key: k, left: l, right: node.right };
                    assert(!keys(l).contains(key));
                    assert(keys(Some(Box::new(n))) =~= keys(Some(Box::new(Node { key: k, left: l, right: r }))).insert(key));
                }
                added
            }
        },
    }
}

} // verus!
