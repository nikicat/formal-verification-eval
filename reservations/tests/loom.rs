//! Every interleaving of concurrent handlers, under loom:
//!
//!     RUSTFLAGS="--cfg loom" cargo test --release --test loom
//!
//! A scenario is two (or, with `LOOM_HANDLERS=3`, three) handlers started
//! together, each a `reserve` (id `r1` or `r2`, quantity 1 or 2, the
//! payment approved or declined) or a `cancel` (`r1` or `r2`), on one item
//! with a stock of 1, as in `ts/src/reservations.tla.ts`. loom runs each
//! scenario once per interleaving of the handlers' store calls, and after
//! each, the stock must be conserved. `fixed` checks every scenario; each
//! `planted_*` expects loom to find its bug in some scenario.
#![cfg(loom)]

use std::sync::atomic::{AtomicUsize, Ordering};

use loom::sync::Arc;
use reservations::{Declined, Payments, Store, cancel, planted, reserve};

const SKU: &str = "a";
const START: u32 = 1;

struct Pay(bool);

impl Payments for Pay {
    fn hold(&self, _id: &str, _qty: u32) -> Result<(), Declined> {
        if self.0 { Err(Declined) } else { Ok(()) }
    }
}

type Reserve = fn(&Store, &Pay, &'static str, &'static str, u32) -> Result<bool, Declined>;

#[derive(Clone, Copy, Debug)]
enum Handler {
    Reserve {
        id: &'static str,
        qty: u32,
        declined: bool,
    },
    Cancel {
        id: &'static str,
    },
}

fn handlers() -> Vec<Handler> {
    let mut out = vec![];
    for id in ["r1", "r2"] {
        for qty in [1, 2] {
            for declined in [false, true] {
                out.push(Handler::Reserve { id, qty, declined });
            }
        }
        out.push(Handler::Cancel { id });
    }
    out
}

/// Every list of `n` handlers.
fn scenarios(n: usize) -> Vec<Vec<Handler>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        out = out
            .into_iter()
            .flat_map(|s| {
                handlers()
                    .into_iter()
                    .map(move |h| [s.clone(), vec![h]].concat())
            })
            .collect();
    }
    out
}

static INTERLEAVINGS: AtomicUsize = AtomicUsize::new(0);

/// Runs `scenario` under loom; panics, with the scenario, if any
/// interleaving breaks the invariant.
fn check(reserve: Reserve, scenario: &[Handler]) {
    let scenario = scenario.to_vec();
    loom::model(move || {
        INTERLEAVINGS.fetch_add(1, Ordering::Relaxed);
        let store = Arc::new(Store::with_items(&[(SKU, START)]));
        let threads: Vec<_> = scenario
            .iter()
            .map(|&h| {
                let store = store.clone();
                loom::thread::spawn(move || match h {
                    Handler::Reserve { id, qty, declined } => {
                        let _ = reserve(&store, &Pay(declined), id, SKU, qty);
                    }
                    Handler::Cancel { id } => {
                        cancel(&store, id);
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        let (stock, held) = store.totals(SKU);
        assert!(
            stock + held == START,
            "not conserved: {scenario:?} ends with {stock} in stock + {held} reserved, from {START}"
        );
    });
}

fn n() -> usize {
    std::env::var("LOOM_HANDLERS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2)
}

#[test]
fn fixed() {
    let all = scenarios(n());
    let start = std::time::Instant::now();
    for (i, s) in all.iter().enumerate() {
        check(reserve::<Pay>, s);
        if n() > 2 && (i + 1) % 100 == 0 {
            let k = INTERLEAVINGS.load(Ordering::Relaxed);
            eprintln!(
                "{} of {} scenarios, {k} interleavings, {:.0?}",
                i + 1,
                all.len(),
                start.elapsed()
            );
        }
    }
    eprintln!(
        "{} scenarios, {} interleavings, all conserve the stock",
        all.len(),
        INTERLEAVINGS.load(Ordering::Relaxed)
    );
}

/// Checks every scenario until one fails; the panic is the expected outcome.
fn find(reserve: Reserve) {
    for s in &scenarios(n()) {
        check(reserve, s);
    }
}

#[test]
#[should_panic(expected = "not conserved")]
fn planted_lost_update() {
    find(planted::reserve_lost_update::<Pay>);
}

#[test]
#[should_panic(expected = "not conserved")]
fn planted_reservation_first() {
    find(planted::reserve_reservation_first::<Pay>);
}

#[test]
#[should_panic(expected = "not conserved")]
fn planted_no_compensation() {
    find(planted::reserve_no_compensation::<Pay>);
}
