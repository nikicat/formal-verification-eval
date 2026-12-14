//! The race that Verus reports in `insert_shared_racy` (verus/demo.rs),
//! reproduced with `std::sync::RwLock`: search under the read lock, insert
//! under the write lock. Runs rounds of concurrent inserts until one leaves
//! the vector unsorted.
use std::sync::{Arc, RwLock};
use std::thread;

fn insert_shared_racy(lock: &RwLock<Vec<u32>>, x: u32) {
    let pos = lock.read().unwrap().partition_point(|&y| y < x);
    // Another thread can insert here, and `pos` goes stale.
    let mut v = lock.write().unwrap();
    if pos <= v.len() {
        v.insert(pos, x);
    }
}

fn main() {
    for round in 1..=10_000 {
        let lock = Arc::new(RwLock::new(Vec::new()));
        let threads: Vec<_> = (0..8u32)
            .map(|t| {
                let lock = Arc::clone(&lock);
                thread::spawn(move || {
                    for i in 0..50 {
                        insert_shared_racy(&lock, (i * 8 + t) * 7919 % 1000);
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        let v = lock.read().unwrap();
        if let Some(i) = v.windows(2).position(|w| w[0] > w[1]) {
            println!(
                "round {round}: unsorted at index {i}: {} > {} (len {})",
                v[i],
                v[i + 1],
                v.len()
            );
            return;
        }
    }
    println!("no race observed in 10000 rounds");
}
