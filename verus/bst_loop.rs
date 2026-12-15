//! `src/bst.rs` with the `insert` Rust programmers write: a loop that moves
//! a `&mut` cursor down the tree (`cur = &mut node.left`) and returns early
//! when the key is already there. Proved with the same specs.
//!
//! Without `#[verifier::loop_isolation(false)]` the postcondition fails at
//! the early `return`. Verus checks a loop body in isolation, knowing of
//! what came before the loop only what the invariant says, and the
//! invariant cannot restate that the ghost copy `fin_root` is
//! `final(self).root`: `final(self)` cannot be named while `cur` borrows from
//! it (verus-lang/verus#3731; verus-lang/verus#3732 lifts that, and the
//! link can then be an invariant). With loop isolation off, the facts from
//! before the loop stay in view.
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

/// All keys strictly between `lo` and `hi`.
pub open spec fn within(s: Set<u32>, lo: int, hi: int) -> bool {
    forall|x: u32| s.contains(x) ==> lo < x < hi
}

/// One level of `keys`, `bst` and `within`, for the node `n`.
proof fn lemma_node(n: Node, lo: int, hi: int)
    ensures
        keys(Some(Box::new(n))) == keys(n.left).union(keys(n.right)).insert(n.key),
        bst(Some(Box::new(n))) == (bst(n.left) && bst(n.right)
            && (forall|x: u32| keys(n.left).contains(x) ==> x < n.key)
            && (forall|x: u32| keys(n.right).contains(x) ==> n.key < x)),
        within(keys(Some(Box::new(n))), lo, hi) == (within(keys(n.left), lo, hi)
            && within(keys(n.right), lo, hi) && lo < n.key < hi),
{
    let t = Some(Box::new(n));
    assert(keys(t) == keys(n.left).union(keys(n.right)).insert(n.key));
    if within(keys(t), lo, hi) {
        assert(keys(t).contains(n.key));
        assert forall|x: u32| keys(n.left).contains(x) implies lo < x < hi by {
            assert(keys(t).contains(x));
        }
        assert forall|x: u32| keys(n.right).contains(x) implies lo < x < hi by {
            assert(keys(t).contains(x));
        }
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
        let ghost (mut lo, mut hi) = (-1int, 0x1_0000_0000int);
        let ghost mut rest = Set::<u32>::empty();
        let ghost fin_root = final(self).root;
        let mut cur = &mut self.root;
        let ghost mut c = *cur;
        let ghost mut fc = *final(cur);
        #[verifier::loop_isolation(false)]
        while let Some(node) = cur
            invariant
                c == *cur,
                fc == *final(cur),
                bst(c),
                within(keys(c), lo, hi),
                lo < key < hi,
                old(self)@ == rest.union(keys(c)),
                forall|x: u32| rest.contains(x) ==> !(lo < x < hi),
                keys(fin_root) == rest.union(keys(fc)),
                bst(fc) && within(keys(fc), lo, hi) ==> bst(fin_root),
            decreases c,
        {
            assert(c == Some(*node));
            let ghost (k, l, r, lo0, hi0) = (node.key, node.left, node.right, lo, hi);
            let ghost fc0 = fc;
            proof { lemma_node(**node, lo, hi) }
            if key < node.key {
                proof {
                    rest = rest.union(keys(r)).insert(k);
                    hi = k as int;
                    c = l;
                }
                cur = &mut node.left;
                proof {
                    assert(fc0 == Some(Box::new(Node { key: k, left: *final(cur), right: r })));
                    lemma_node(Node { key: k, left: *final(cur), right: r }, lo0, hi0);
                    if within(keys(*final(cur)), lo, hi) {
                        assert forall|x: u32| keys(*final(cur)).contains(x) implies lo0 < x < hi0 by {}
                    }
                    fc = *final(cur);
                }
            } else if key > node.key {
                proof {
                    rest = rest.union(keys(l)).insert(k);
                    lo = k as int;
                    c = r;
                }
                cur = &mut node.right;
                proof {
                    assert(fc0 == Some(Box::new(Node { key: k, left: l, right: *final(cur) })));
                    lemma_node(Node { key: k, left: l, right: *final(cur) }, lo0, hi0);
                    if within(keys(*final(cur)), lo, hi) {
                        assert forall|x: u32| keys(*final(cur)).contains(x) implies lo0 < x < hi0 by {}
                    }
                    fc = *final(cur);
                }
            } else {
                assert(keys(fin_root) =~= old(self)@.insert(key));
                return false;
            }
        }
        *cur = Some(Box::new(Node { key, left: None, right: None }));
        true
    }
}

} // verus!
