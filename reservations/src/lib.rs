//! Stock reservations over a shared store, as in `ts/src/reservations.ts`,
//! with threads as the handlers.
//!
//! The store is behind a lock, and each of its methods takes the lock once:
//! like one database call, or one `await` of the TypeScript version, each
//! call is atomic, and between two calls of one handler, any other handler
//! can run. The same two rules keep the shared entities consistent:
//! - an item's stock changes only by a compare-and-set on its version,
//!   retried on conflict;
//! - a reservation is added and taken out by one atomic call each.
//!
//! The invariant, once no handler is running: each item's stock plus its
//! reservations is what it started with, and stock is never negative.
//!
//! `planted` has the three bugs of `ts/demo/`, for loom to find
//! (`tests/loom.rs`).

use std::collections::BTreeMap;

#[cfg(loom)]
use loom::sync::Mutex;
#[cfg(not(loom))]
use std::sync::Mutex;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Item {
    pub stock: u32,
    pub version: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reservation {
    pub sku: &'static str,
    pub qty: u32,
}

#[derive(Default)]
struct State {
    items: BTreeMap<&'static str, Item>,
    reservations: BTreeMap<&'static str, Reservation>,
}

/// The shared state. Each method is one atomic step.
#[derive(Default)]
pub struct Store(Mutex<State>);

impl Store {
    pub fn with_items(items: &[(&'static str, u32)]) -> Self {
        let mut s = State::default();
        for &(sku, stock) in items {
            s.items.insert(sku, Item { stock, version: 0 });
        }
        Store(Mutex::new(s))
    }

    pub fn get_item(&self, sku: &str) -> Option<Item> {
        self.0.lock().unwrap().items.get(sku).copied()
    }

    /// Writes `item` only if the stored version is still `expected`.
    pub fn put_item_if(&self, sku: &str, expected: u32, item: Item) -> bool {
        let mut s = self.0.lock().unwrap();
        match s.items.get_mut(sku) {
            Some(it) if it.version == expected => {
                *it = item;
                true
            }
            _ => false,
        }
    }

    /// Adds the reservation unless `id` is taken; returns whether it did.
    pub fn add_reservation(&self, id: &'static str, r: Reservation) -> bool {
        let mut s = self.0.lock().unwrap();
        if s.reservations.contains_key(id) {
            return false;
        }
        s.reservations.insert(id, r);
        true
    }

    /// Removes the reservation and returns it, or `None` if it is gone.
    pub fn take_reservation(&self, id: &str) -> Option<Reservation> {
        self.0.lock().unwrap().reservations.remove(id)
    }

    /// For the checks: the stock of `sku` and what its reservations hold.
    pub fn totals(&self, sku: &str) -> (u32, u32) {
        let s = self.0.lock().unwrap();
        let held = s
            .reservations
            .values()
            .filter(|r| r.sku == sku)
            .map(|r| r.qty)
            .sum();
        (s.items[sku].stock, held)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Declined;

pub trait Payments {
    /// Holds the payment for a reservation, or declines it.
    fn hold(&self, id: &str, qty: u32) -> Result<(), Declined>;
}

/// The item after its stock changes by `delta`.
pub fn adjusted(item: Item, delta: i64) -> Item {
    let stock = i64::from(item.stock) + delta;
    Item {
        stock: u32::try_from(stock).expect("stock stays non-negative"),
        version: item.version + 1,
    }
}

/// Changes an item's stock by `delta`, unless that would make it negative.
fn adjust(store: &Store, sku: &str, delta: i64) -> bool {
    loop {
        let Some(item) = store.get_item(sku) else {
            return false;
        };
        if i64::from(item.stock) + delta < 0 {
            return false;
        }
        if store.put_item_if(sku, item.version, adjusted(item, delta)) {
            return true;
        }
    }
}

/// Reserves `qty` of `sku` as reservation `id`. `Ok(false)` if there is
/// not enough stock or `id` is taken; `Err` if the payment is declined.
/// Either way it puts the stock back first.
pub fn reserve<P: Payments>(
    store: &Store,
    payments: &P,
    id: &'static str,
    sku: &'static str,
    qty: u32,
) -> Result<bool, Declined> {
    let q = i64::from(qty);
    if !adjust(store, sku, -q) {
        return Ok(false);
    }
    if let Err(e) = payments.hold(id, qty) {
        adjust(store, sku, q);
        return Err(e);
    }
    if store.add_reservation(id, Reservation { sku, qty }) {
        return Ok(true);
    }
    adjust(store, sku, q);
    Ok(false)
}

/// Cancels reservation `id` and returns its stock. False if it is gone.
pub fn cancel(store: &Store, id: &str) -> bool {
    let Some(r) = store.take_reservation(id) else {
        return false;
    };
    adjust(store, r.sku, i64::from(r.qty));
    true
}

/// The three bugs of `ts/demo/reservations.*.ts`, each in its own copy of
/// the function it changes. Expected to fail.
pub mod planted {
    use super::*;

    /// The compare-and-set's result is ignored, as if the retry loop had
    /// been dropped: a concurrent change is lost.
    pub fn reserve_lost_update<P: Payments>(
        store: &Store,
        payments: &P,
        id: &'static str,
        sku: &'static str,
        qty: u32,
    ) -> Result<bool, Declined> {
        fn adjust(store: &Store, sku: &str, delta: i64) -> bool {
            let Some(item) = store.get_item(sku) else {
                return false;
            };
            if i64::from(item.stock) + delta < 0 {
                return false;
            }
            store.put_item_if(sku, item.version, adjusted(item, delta)); // BUG: may not have written
            true
        }
        let q = i64::from(qty);
        if !adjust(store, sku, -q) {
            return Ok(false);
        }
        if let Err(e) = payments.hold(id, qty) {
            adjust(store, sku, q);
            return Err(e);
        }
        if store.add_reservation(id, Reservation { sku, qty }) {
            return Ok(true);
        }
        adjust(store, sku, q);
        Ok(false)
    }

    /// The reservation is written before the stock is taken: right in
    /// sequence, wrong when a cancel runs in between.
    pub fn reserve_reservation_first<P: Payments>(
        store: &Store,
        payments: &P,
        id: &'static str,
        sku: &'static str,
        qty: u32,
    ) -> Result<bool, Declined> {
        let q = i64::from(qty);
        if !store.add_reservation(id, Reservation { sku, qty }) {
            return Ok(false); // BUG: before the stock is taken
        }
        if !adjust(store, sku, -q) {
            store.take_reservation(id);
            return Ok(false);
        }
        if let Err(e) = payments.hold(id, qty) {
            store.take_reservation(id);
            adjust(store, sku, q);
            return Err(e);
        }
        Ok(true)
    }

    /// A declined payment does not put the stock back.
    pub fn reserve_no_compensation<P: Payments>(
        store: &Store,
        payments: &P,
        id: &'static str,
        sku: &'static str,
        qty: u32,
    ) -> Result<bool, Declined> {
        let q = i64::from(qty);
        if !adjust(store, sku, -q) {
            return Ok(false);
        }
        payments.hold(id, qty)?; // BUG: the stock taken above is not put back
        if store.add_reservation(id, Reservation { sku, qty }) {
            return Ok(true);
        }
        adjust(store, sku, q);
        Ok(false)
    }
}
