//! Every interleaving of a producer and a consumer, under loom's model of
//! the C++11 memory model:
//!
//!     RUSTFLAGS="--cfg loom" cargo test --release --test loom
//!
//! For the fixed queue, every check holds. `planted` runs the same scenario
//! on the planted bugs and expects loom to report each.
#![cfg(loom)]

use spsc::{Flavor, Fixed, channel_of, planted};

/// The producer sends 1..=3 through a queue of capacity 1, so the slots
/// wrap and the producer waits on a full queue; the consumer checks that
/// they arrive in order.
fn scenario<F: Flavor>() {
    loom::model(|| {
        let (mut p, mut c) = channel_of::<usize, F>(1);
        let producer = loom::thread::spawn(move || {
            for i in 1..=3 {
                let mut v = i;
                while let Err(back) = p.push(v) {
                    v = back;
                    loom::thread::yield_now();
                }
            }
        });
        for i in 1..=3 {
            loop {
                if let Some(v) = c.pop() {
                    assert_eq!(v, i);
                    break;
                }
                loom::thread::yield_now();
            }
        }
        producer.join().unwrap();
    });
}

#[test]
fn fixed() {
    scenario::<Fixed>();
}

/// Expected to fail: the consumer reads a slot the producer is writing.
#[test]
#[ignore = "planted bug: run with --ignored"]
fn planted_early_tail() {
    scenario::<planted::EarlyTail>();
}

/// Expected to fail: the consumer reads a slot whose write it cannot see.
#[test]
#[ignore = "planted bug: run with --ignored"]
fn planted_relaxed_tail() {
    scenario::<planted::RelaxedTail>();
}
