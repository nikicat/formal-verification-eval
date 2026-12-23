//! Contract tests: answers on fixed inputs, proved from the specs alone. A
//! weaker spec fails them.
use crate::interval_set::IntervalSet;
use crate::sorted::{insert_sorted, lower_bound};
use crate::vector::Vector;
use flux_rs::attrs::*;

/// In `[3, 3, 3]`, the lower bound of 3 is the first copy (PR #1 returned a
/// later one).
#[proven_externally]
#[spec(fn() -> usize[0])]
pub fn lower_bound_first_copy() -> usize {
    let mut a = Vector::new();
    a.push(3);
    a.push(3);
    a.push(3);
    lower_bound(&a, 3)
}

#[proven_externally]
#[spec(fn() -> (u32[1], u32[2], u32[3]))]
pub fn insert_between() -> (u32, u32, u32) {
    let mut v = Vector::new();
    v.push(1);
    v.push(3);
    insert_sorted(&mut v, 2);
    (v.get(0), v.get(1), v.get(2))
}

/// `[10, 20)` and `[20, 30)`, without `[12, 15)`.
#[proven_externally]
#[spec(fn() -> (bool[true], bool[false], bool[true], bool[false]))]
pub fn split_range() -> (bool, bool, bool, bool) {
    let mut s = IntervalSet::new();
    s.insert_range(10, 20);
    s.insert_range(20, 30);
    s.remove_range(12, 15);
    (
        s.contains(11),
        s.contains(12),
        s.contains(20),
        s.contains(30),
    )
}
