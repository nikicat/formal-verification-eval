//! The baseline for loom: run the scenario of each planted bug many times
//! on real threads, and count how often the stock is not conserved.
//!
//!     cargo run --release --example stress
//!
//! The scenarios are the ones loom reports first (`tests/loom.rs`).
use std::sync::Arc;
use std::thread;

use reservations::{Declined, Payments, Store, cancel, planted, reserve};

const RUNS: usize = 100_000;

struct Pay(bool);

impl Payments for Pay {
    fn hold(&self, _id: &str, _qty: u32) -> Result<(), Declined> {
        if self.0 { Err(Declined) } else { Ok(()) }
    }
}

type Reserve = fn(&Store, &Pay, &'static str, &'static str, u32) -> Result<bool, Declined>;

#[derive(Clone, Copy)]
enum H {
    Reserve(&'static str, bool),
    Cancel(&'static str),
}

/// How many of `RUNS` runs of `scenario` break conservation, with a stock of 1.
fn broken(reserve: Reserve, scenario: [H; 2]) -> usize {
    (0..RUNS)
        .filter(|_| {
            let store = Arc::new(Store::with_items(&[("a", 1)]));
            let threads: Vec<_> = scenario
                .iter()
                .map(|&h| {
                    let store = store.clone();
                    thread::spawn(move || match h {
                        H::Reserve(id, declined) => {
                            let _ = reserve(&store, &Pay(declined), id, "a", 1);
                        }
                        H::Cancel(id) => {
                            cancel(&store, id);
                        }
                    })
                })
                .collect();
            for t in threads {
                t.join().unwrap();
            }
            let (stock, held) = store.totals("a");
            stock + held != 1
        })
        .count()
}

fn main() {
    let cases: [(&str, Reserve, [H; 2]); 4] = [
        (
            "fixed",
            reserve::<Pay>,
            [H::Reserve("r1", false), H::Reserve("r2", false)],
        ),
        (
            "lost update",
            planted::reserve_lost_update::<Pay>,
            [H::Reserve("r1", false), H::Reserve("r1", false)],
        ),
        (
            "reservation first",
            planted::reserve_reservation_first::<Pay>,
            [H::Reserve("r1", true), H::Cancel("r1")],
        ),
        (
            "no compensation",
            planted::reserve_no_compensation::<Pay>,
            [H::Reserve("r1", false), H::Reserve("r1", true)],
        ),
    ];
    for (name, f, scenario) in cases {
        println!("{name}: broken in {} of {RUNS} runs", broken(f, scenario));
    }
}
