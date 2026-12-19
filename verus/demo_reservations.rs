//! `verus/reservations.rs` with the three planted bugs of
//! `reservations/src/lib.rs` (`planted`), each in its own copy of the
//! function it changes, for `make verus-demo-check`: expected to fail,
//! one error per bug.
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::thread::spawn;

verus! {

pub const START: u32 = 1;

pub struct Store {
    pub stock: u32,
    pub version: u32,
    /// The quantity reserved under each id, 0 for none.
    pub res: [u32; 2],
    /// What each handler has in flight: the authority halves of their tokens.
    pub flight0: Tracked<GhostVarAuth<nat>>,
    pub flight1: Tracked<GhostVarAuth<nat>>,
}

/// The lock invariant, with the ids of the two handlers' tokens.
pub struct Balance {
    pub id0: Loc,
    pub id1: Loc,
}

impl RwLockPredicate<Store> for Balance {
    open spec fn inv(self, s: Store) -> bool {
        &&& s.flight0@.id() == self.id0
        &&& s.flight1@.id() == self.id1
        &&& s.stock as nat + s.res[0] as nat + s.res[1] as nat + s.flight0@@ + s.flight1@@ == START as nat
    }
}

pub type Shared = RwLock<Store, Balance>;

/// A handler's token: its amount in flight.
pub type Token = GhostVar<nat>;

/// Handler `h` (0 or 1) has `amount` in flight.
pub open spec fn holds(lock: &Shared, h: usize, t: Token, amount: nat) -> bool {
    &&& h < 2
    &&& t.id() == (if h == 0 { lock.pred().id0 } else { lock.pred().id1 })
    &&& t@ == amount
}

/// Sets handler `h`'s amount in flight, in the store and in its token.
proof fn move_flight(tracked s: &mut Store, b: Balance, h: usize, tracked t: &mut Token, amount: nat)
    requires
        h < 2,
        old(t).id() == (if h == 0 { b.id0 } else { b.id1 }),
        old(s).flight0@.id() == b.id0,
        old(s).flight1@.id() == b.id1,
    ensures
        final(t).id() == old(t).id(),
        final(t)@ == amount,
        final(s).flight0@.id() == b.id0,
        final(s).flight1@.id() == b.id1,
        h == 0 ==> final(s).flight0@@ == amount && final(s).flight0@@ - old(s).flight0@@ == amount - old(t)@ && final(s).flight1 == old(s).flight1,
        h == 1 ==> final(s).flight1@@ == amount && final(s).flight1@@ - old(s).flight1@@ == amount - old(t)@ && final(s).flight0 == old(s).flight0,
        final(s).stock == old(s).stock,
        final(s).version == old(s).version,
        final(s).res == old(s).res,
{
    if h == 0 {
        s.flight0.borrow_mut().agree(t);
        s.flight0.borrow_mut().update(t, amount);
    } else {
        s.flight1.borrow_mut().agree(t);
        s.flight1.borrow_mut().update(t, amount);
    }
}

/// One store call: the item's stock and version.
pub fn get_item(lock: &Shared) -> (r: (u32, u32)) {
    let read = lock.acquire_read();
    let s = read.borrow();
    let r = (s.stock, s.version);
    read.release_read();
    r
}

/// One store call: writes `stock` if the item is still `(old_stock,
/// version)`, and moves the difference into or out of the caller's
/// flight. True if it wrote.
pub fn put_item_if(lock: &Shared, old_stock: u32, version: u32, stock: u32, h: usize, Tracked(t): Tracked<&mut Token>, Ghost(amount): Ghost<nat>) -> (wrote: bool)
    requires
        holds(lock, h, *old(t), amount),
        old_stock as int + amount >= stock as int,
    ensures
        wrote ==> holds(lock, h, *final(t), (amount + old_stock - stock) as nat),
        !wrote ==> holds(lock, h, *final(t), amount),
{
    let (mut s, handle) = lock.acquire_write();
    if s.stock == old_stock && s.version == version && version < u32::MAX {
        proof { move_flight(&mut s, lock.pred(), h, t, (amount + old_stock - stock) as nat); }
        s.stock = stock;
        s.version = version + 1;
        handle.release_write(s);
        true
    } else {
        handle.release_write(s);
        false
    }
}

/// One store call: adds the reservation unless `id` is taken; moves `qty`
/// from the caller's flight into it. True if it added.
pub fn add_reservation(lock: &Shared, id: usize, qty: u32, h: usize, Tracked(t): Tracked<&mut Token>, Ghost(amount): Ghost<nat>) -> (added: bool)
    requires
        id < 2,
        holds(lock, h, *old(t), amount),
        qty <= amount,
    ensures
        added ==> holds(lock, h, *final(t), (amount - qty) as nat),
        !added ==> holds(lock, h, *final(t), amount),
{
    let (mut s, handle) = lock.acquire_write();
    if s.res[id] == 0 && qty > 0 {
        proof { move_flight(&mut s, lock.pred(), h, t, (amount - qty) as nat); }
        s.res[id] = qty;
        handle.release_write(s);
        true
    } else {
        handle.release_write(s);
        false
    }
}

/// One store call: removes the reservation and returns its quantity (0 if
/// there is none), which moves into the caller's flight.
pub fn take_reservation(lock: &Shared, id: usize, h: usize, Tracked(t): Tracked<&mut Token>, Ghost(amount): Ghost<nat>) -> (qty: u32)
    requires
        id < 2,
        holds(lock, h, *old(t), amount),
    ensures
        holds(lock, h, *final(t), (amount + qty) as nat),
{
    let (mut s, handle) = lock.acquire_write();
    let qty = s.res[id];
    proof { move_flight(&mut s, lock.pred(), h, t, (amount + qty) as nat); }
    s.res[id] = 0;
    handle.release_write(s);
    qty
}

/// Takes `qty` from the stock (`give == false`) or gives it back, by
/// compare-and-set, retried on conflict. False if there is not enough stock.
#[verifier::exec_allows_no_decreases_clause]
pub fn adjust(lock: &Shared, qty: u32, give: bool, h: usize, Tracked(t): Tracked<&mut Token>, Ghost(amount): Ghost<nat>) -> (done: bool)
    requires
        holds(lock, h, *old(t), amount),
        give ==> qty <= amount,
    ensures
        done && !give ==> holds(lock, h, *final(t), (amount + qty) as nat),
        done && give ==> holds(lock, h, *final(t), (amount - qty) as nat),
        !done ==> !give && holds(lock, h, *final(t), amount),
{
    loop
        invariant
            holds(lock, h, *t, amount),
            give ==> qty <= amount,
    {
        let (stock, version) = get_item(lock);
        if give {
            if stock > u32::MAX - qty {
                continue;  // cannot happen while the invariant holds; retried
            }
            if put_item_if(lock, stock, version, stock + qty, h, Tracked(t), Ghost(amount)) {
                return true;
            }
        } else {
            if stock < qty {
                return false;
            }
            if put_item_if(lock, stock, version, stock - qty, h, Tracked(t), Ghost(amount)) {
                return true;
            }
        }
    }
}

/// Reserves `qty` under `id`; `approved` is what the payment service
/// answers, so every outcome is covered. Ends with nothing in flight,
/// whatever happens.
pub fn reserve(lock: &Shared, id: usize, qty: u32, approved: bool, h: usize, Tracked(t): Tracked<&mut Token>) -> (ok: bool)
    requires
        id < 2,
        holds(lock, h, *old(t), 0),
    ensures
        holds(lock, h, *final(t), 0),
{
    if !adjust(lock, qty, false, h, Tracked(t), Ghost(0nat)) {
        return false;
    }
    if !approved {
        adjust(lock, qty, true, h, Tracked(t), Ghost(qty as nat));
        return false;
    }
    if add_reservation(lock, id, qty, h, Tracked(t), Ghost(qty as nat)) {
        return true;
    }
    adjust(lock, qty, true, h, Tracked(t), Ghost(qty as nat));
    false
}

/// Cancels the reservation `id` and returns its stock. Ends with nothing in
/// flight.
pub fn cancel(lock: &Shared, id: usize, h: usize, Tracked(t): Tracked<&mut Token>) -> (ok: bool)
    requires
        id < 2,
        holds(lock, h, *old(t), 0),
    ensures
        holds(lock, h, *final(t), 0),
{
    let qty = take_reservation(lock, id, h, Tracked(t), Ghost(0nat));
    if qty == 0 {
        return false;
    }
    adjust(lock, qty, true, h, Tracked(t), Ghost(qty as nat));
    true
}

/// A handler: a reserve, or a cancel.
pub enum Handler {
    Reserve { id: usize, qty: u32, approved: bool },
    Cancel { id: usize },
}

pub open spec fn valid(h: Handler) -> bool {
    match h {
        Handler::Reserve { id, .. } => id < 2,
        Handler::Cancel { id } => id < 2,
    }
}

pub fn run(lock: &Shared, job: Handler, h: usize, Tracked(t): Tracked<&mut Token>)
    requires
        valid(job),
        holds(lock, h, *old(t), 0),
    ensures
        holds(lock, h, *final(t), 0),
{
    match job {
        Handler::Reserve { id, qty, approved } => { reserve(lock, id, qty, approved, h, Tracked(t)); },
        Handler::Cancel { id } => { cancel(lock, id, h, Tracked(t)); },
    }
}

/// Two handlers on two threads, on one item with a stock of START. Once
/// both have returned, the stock and the two reservations add up to START.
/// None if a thread panicked: its token, and so the proof, is lost with it.
pub fn two_handlers(a: Handler, b: Handler) -> (r: Option<(u32, u32, u32)>)
    requires
        valid(a),
        valid(b),
    ensures
        r matches Some(v) ==> v.0 as nat + v.1 as nat + v.2 as nat == START as nat,
{
    let tracked (auth0, var0) = GhostVarAuth::<nat>::new(0);
    let tracked (auth1, var1) = GhostVarAuth::<nat>::new(0);
    let ghost bal = Balance { id0: auth0.id(), id1: auth1.id() };
    let store = Store { stock: START, version: 0, res: [0, 0], flight0: Tracked(auth0), flight1: Tracked(auth1) };
    let lock: Arc<Shared> = Arc::new(RwLock::new(store, Ghost(bal)));
    let l0 = lock.clone();
    let ta = spawn(move || -> (r: Tracked<Token>)
        ensures holds(&*l0, 0, r@, 0),
    {
        let tracked mut t = var0;
        run(&*l0, a, 0, Tracked(&mut t));
        Tracked(t)
    });
    let l1 = lock.clone();
    let tb = spawn(move || -> (r: Tracked<Token>)
        ensures holds(&*l1, 1, r@, 0),
    {
        let tracked mut t = var1;
        run(&*l1, b, 1, Tracked(&mut t));
        Tracked(t)
    });
    let Tracked(t0) = match ta.join() {
        Result::Ok(t) => t,
        Result::Err(_) => return None,
    };
    let Tracked(t1) = match tb.join() {
        Result::Ok(t) => t,
        Result::Err(_) => return None,
    };
    let (s, handle) = lock.acquire_write();
    let r = (s.stock, s.res[0], s.res[1]);
    proof {
        s.flight0.borrow().agree(&t0);
        s.flight1.borrow().agree(&t1);
    }
    handle.release_write(s);
    Some(r)
}


// ---- The planted bugs ----

/// `adjust` without its retry: a failed compare-and-set is ignored.
pub fn adjust_lost_update(lock: &Shared, qty: u32, h: usize, Tracked(t): Tracked<&mut Token>) -> (done: bool)
    requires
        holds(lock, h, *old(t), 0),
    ensures
        done ==> holds(lock, h, *final(t), qty as nat),
        !done ==> holds(lock, h, *final(t), 0),
{
    let (stock, version) = get_item(lock);
    if stock < qty {
        return false;
    }
    put_item_if(lock, stock, version, stock - qty, h, Tracked(t), Ghost(0nat));
    true // BUG: the write may not have happened
}

/// The reservation is written before the stock is taken.
pub fn reserve_reservation_first(lock: &Shared, id: usize, qty: u32, h: usize, Tracked(t): Tracked<&mut Token>) -> (ok: bool)
    requires
        id < 2,
        holds(lock, h, *old(t), 0),
    ensures
        holds(lock, h, *final(t), 0),
{
    if !add_reservation(lock, id, qty, h, Tracked(t), Ghost(0nat)) { // BUG: before the stock is taken
        return false;
    }
    if !adjust(lock, qty, false, h, Tracked(t), Ghost(0nat)) {
        take_reservation(lock, id, h, Tracked(t), Ghost(0nat));
        return false;
    }
    true
}

/// A declined payment does not put the stock back.
pub fn reserve_no_compensation(lock: &Shared, id: usize, qty: u32, approved: bool, h: usize, Tracked(t): Tracked<&mut Token>) -> (ok: bool)
    requires
        id < 2,
        holds(lock, h, *old(t), 0),
    ensures
        holds(lock, h, *final(t), 0),
{
    if !adjust(lock, qty, false, h, Tracked(t), Ghost(0nat)) {
        return false;
    }
    if !approved {
        return false; // BUG: the stock taken above is not put back
    }
    if add_reservation(lock, id, qty, h, Tracked(t), Ghost(qty as nat)) {
        return true;
    }
    adjust(lock, qty, true, h, Tracked(t), Ghost(qty as nat));
    false
}

} // verus!
