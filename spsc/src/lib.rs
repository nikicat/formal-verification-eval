//! A lock-free single-producer, single-consumer (SPSC) ring buffer.
//!
//! The producer owns `tail`, the next slot to write; the consumer owns
//! `head`, the next slot to read. Each publishes its index with a
//! `Release` store and reads the other's with an `Acquire` load, so a
//! slot's contents are visible before the index that hands it over. One
//! slot always stays empty, so that `head == tail` means empty and
//! `tail + 1 == head` (wrapping) means full.
//!
//! The protocol is the one of Verus's SPSC FIFO example; `verus/spsc.rs`
//! is this code transcribed into Verus's vocabulary (`PCell`s and atomics
//! carrying ghost tokens) and proved there. `tests/loom.rs` checks this
//! code itself under every interleaving and weak-memory behaviour loom
//! models.
//!
//! `planted` has the same queue with one of two bugs, for comparing the
//! approaches (`make spsc-demo`).

use std::marker::PhantomData;
use std::mem::MaybeUninit;

#[cfg(loom)]
use loom::{
    cell::UnsafeCell,
    sync::Arc,
    sync::atomic::{AtomicUsize, Ordering},
};
#[cfg(not(loom))]
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

/// `std`'s `UnsafeCell` with the closure API of loom's, which tracks every
/// access to report data races.
#[cfg(not(loom))]
struct UnsafeCell<T>(std::cell::UnsafeCell<T>);

#[cfg(not(loom))]
impl<T> UnsafeCell<T> {
    fn new(v: T) -> Self {
        Self(std::cell::UnsafeCell::new(v))
    }
    fn with<R>(&self, f: impl FnOnce(*const T) -> R) -> R {
        f(self.0.get())
    }
    fn with_mut<R>(&self, f: impl FnOnce(*mut T) -> R) -> R {
        f(self.0.get())
    }
}

/// Which version of the queue: `Fixed`, or one with a planted bug.
pub trait Flavor: 'static {
    /// The producer publishes the slot (stores `tail`) before writing it.
    const EARLY_TAIL: bool = false;
    /// How the producer publishes `tail`.
    const TAIL_STORE: Ordering = Ordering::Release;
}

/// The correct queue.
pub struct Fixed;
impl Flavor for Fixed {}

struct Shared<T> {
    slots: Box<[UnsafeCell<MaybeUninit<T>>]>,
    /// The next slot to read; written only by the consumer.
    head: AtomicUsize,
    /// The next slot to write; written only by the producer.
    tail: AtomicUsize,
}

// The slots are shared, but the protocol gives each to one side at a time.
unsafe impl<T: Send> Send for Shared<T> {}
unsafe impl<T: Send> Sync for Shared<T> {}

impl<T> Shared<T> {
    fn next(&self, i: usize) -> usize {
        if i + 1 == self.slots.len() { 0 } else { i + 1 }
    }
}

impl<T> Drop for Shared<T> {
    /// Drops the values still in the queue. Both sides are gone, so the
    /// indices are final.
    fn drop(&mut self) {
        let mut i = self.head.load(Ordering::Acquire);
        let tail = self.tail.load(Ordering::Acquire);
        while i != tail {
            self.slots[i].with_mut(|p| unsafe { (*p).assume_init_drop() });
            i = self.next(i);
        }
    }
}

/// The sending side.
pub struct Producer<T, F: Flavor = Fixed> {
    shared: Arc<Shared<T>>,
    tail: usize,
    flavor: PhantomData<fn() -> F>,
}

/// The receiving side.
pub struct Consumer<T, F: Flavor = Fixed> {
    shared: Arc<Shared<T>>,
    head: usize,
    flavor: PhantomData<fn() -> F>,
}

/// A queue that holds up to `capacity` values.
pub fn channel<T>(capacity: usize) -> (Producer<T>, Consumer<T>) {
    channel_of(capacity)
}

/// `channel`, of any flavor.
pub fn channel_of<T, F: Flavor>(capacity: usize) -> (Producer<T, F>, Consumer<T, F>) {
    // One slot more than the capacity: it stays empty, so full and empty
    // look different.
    let slots = (0..capacity + 1).map(|_| UnsafeCell::new(MaybeUninit::uninit())).collect();
    let shared = Arc::new(Shared { slots, head: AtomicUsize::new(0), tail: AtomicUsize::new(0) });
    (
        Producer { shared: shared.clone(), tail: 0, flavor: PhantomData },
        Consumer { shared, head: 0, flavor: PhantomData },
    )
}

impl<T, F: Flavor> Producer<T, F> {
    /// Appends `value`, or hands it back if the queue is full.
    pub fn push(&mut self, value: T) -> Result<(), T> {
        let s = &*self.shared;
        let next = s.next(self.tail);
        if next == s.head.load(Ordering::Acquire) {
            return Err(value);
        }
        if F::EARLY_TAIL {
            s.tail.store(next, F::TAIL_STORE);
        }
        // The slot is free: the consumer has moved past it.
        s.slots[self.tail].with_mut(|p| unsafe { (*p).write(value) });
        if !F::EARLY_TAIL {
            s.tail.store(next, F::TAIL_STORE);
        }
        self.tail = next;
        Ok(())
    }
}

impl<T, F: Flavor> Consumer<T, F> {
    /// Takes the oldest value, if there is one.
    pub fn pop(&mut self) -> Option<T> {
        let s = &*self.shared;
        if self.head == s.tail.load(Ordering::Acquire) {
            return None;
        }
        let next = s.next(self.head);
        // The slot is full: the producer has moved past it.
        let value = s.slots[self.head].with(|p| unsafe { (*p).assume_init_read() });
        s.head.store(next, Ordering::Release);
        self.head = next;
        Some(value)
    }
}

/// The queue with a planted bug, for `make spsc-demo`.
pub mod planted {
    use super::{Flavor, Ordering};

    /// The producer stores `tail` before it writes the slot, so the
    /// consumer may read the slot before the value is in it. Sequential
    /// tests cannot see it: `push` returns before the next `pop`.
    pub struct EarlyTail;
    impl Flavor for EarlyTail {
        const EARLY_TAIL: bool = true;
    }

    /// The producer publishes `tail` with `Relaxed`, so the consumer may see
    /// the new `tail` before the value written into the slot. On x86 the
    /// hardware orders the stores anyway.
    pub struct RelaxedTail;
    impl Flavor for RelaxedTail {
        const TAIL_STORE: Ordering = Ordering::Relaxed;
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;

    #[test]
    fn fifo_full_and_empty() {
        let (mut p, mut c) = channel(2);
        assert_eq!(c.pop(), None);
        assert_eq!(p.push(1), Ok(()));
        assert_eq!(p.push(2), Ok(()));
        assert_eq!(p.push(3), Err(3));
        assert_eq!(c.pop(), Some(1));
        assert_eq!(p.push(3), Ok(()));
        assert_eq!(c.pop(), Some(2));
        assert_eq!(c.pop(), Some(3));
        assert_eq!(c.pop(), None);
    }

    #[test]
    fn drops_what_is_left() {
        let v = std::sync::Arc::new(());
        let (mut p, c) = channel(3);
        p.push(v.clone()).unwrap();
        p.push(v.clone()).unwrap();
        drop((p, c));
        assert_eq!(std::sync::Arc::strong_count(&v), 1);
    }

    /// Two threads, many values through a small queue: every value arrives,
    /// in order.
    #[test]
    fn stress() {
        assert_eq!(crate::stress::<Fixed>(200_000, 4), None);
    }
}

/// Sends `n` values through a queue of `capacity` between two threads, and
/// returns the first value that arrived out of order, if any.
#[cfg(not(loom))]
pub fn stress<F: Flavor>(n: u64, capacity: usize) -> Option<(u64, u64)> {
    let (mut p, mut c) = channel_of::<u64, F>(capacity);
    let producer = std::thread::spawn(move || {
        for i in 0..n {
            let mut v = i;
            while let Err(back) = p.push(v) {
                v = back;
                std::hint::spin_loop();
            }
        }
    });
    let mut bad = None;
    let mut expected = 0;
    while expected < n {
        if let Some(v) = c.pop() {
            if v != expected && bad.is_none() {
                bad = Some((expected, v));
            }
            expected += 1;
        } else {
            std::hint::spin_loop();
        }
    }
    producer.join().unwrap();
    bad
}
