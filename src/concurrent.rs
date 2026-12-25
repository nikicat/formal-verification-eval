//! Concurrency sample: threads inserting into one shared sorted `Vec` behind
//! a lock, `vstd::rwlock::RwLock`, whose lock carries an invariant. Aeneas
//! has no counterpart: it does not translate threads or locks.
//!
//! Proved: whatever the interleaving of the threads, the vector in the lock
//! is sorted every time the lock is released, no thread panics on arithmetic
//! or indexing, and the result is sorted.
//!
//! Not proved: that every insert lands, or what the result contains. That is
//! a statement about all the threads together, and needs ghost state shared
//! between them (e.g. `vstd::tokens`), beyond what a lock invariant can say.
use super::{insert_sorted, sorted};
use std::sync::Arc;
use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::thread::{spawn, JoinHandle};

verus! {

/// The most elements the shared vector holds. `insert_sorted` needs room
/// for one more element, which the lock invariant guarantees below this.
pub const MAX_LEN: usize = 1_000_000;

/// The lock invariant: checked by Verus at every `release_write`, assumed at
/// every acquire.
pub struct SortedVec;

impl RwLockPredicate<Vec<u32>> for SortedVec {
    open spec fn inv(self, v: Vec<u32>) -> bool {
        sorted(v@) && v.len() <= MAX_LEN
    }
}

pub type SharedSorted = RwLock<Vec<u32>, SortedVec>;

/// One critical section: inserts `x` unless the vector is full. Returns
/// whether it inserted.
pub fn insert_shared(lock: &SharedSorted, x: u32) -> bool {
    let (mut v, handle) = lock.acquire_write();
    let inserted = if v.len() < MAX_LEN {
        insert_sorted(&mut v, x);
        true
    } else {
        false
    };
    // Verus checks the lock invariant here: `v` must still be sorted.
    handle.release_write(v);
    inserted
}

/// Inserts every `xs[i]` into an empty shared vector, one thread per
/// element, and returns the final vector.
pub fn concurrent_inserts(xs: &Vec<u32>) -> (r: Vec<u32>)
    ensures
        sorted(r@),
{
    let lock: Arc<SharedSorted> = Arc::new(RwLock::new(Vec::new(), Ghost(SortedVec)));
    let mut handles: Vec<JoinHandle<bool>> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len()
        decreases xs.len() - i,
    {
        let x = xs[i];
        let l = lock.clone();
        handles.push(spawn(move || -> (inserted: bool) { insert_shared(&*l, x) }));
        i += 1;
    }
    while handles.len() > 0
        decreases handles.len(),
    {
        let h = handles.pop().unwrap();
        let _ = h.join();
    }
    let (v, handle) = lock.acquire_write();
    let r = v.clone();
    handle.release_write(v);
    r
}

} // verus!
