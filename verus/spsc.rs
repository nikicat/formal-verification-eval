//! `spsc/src/lib.rs`, transcribed into Verus and proved: the producer and
//! the consumer never touch the same slot at once, the consumer only reads
//! slots the producer has filled, and the producer only fills empty ones.
//! Not proved: that values come out in the order they went in.
//!
//! The protocol, as a tokenized state machine, and its invariants are
//! Verus's own SPSC FIFO example (`examples/state_machines/tutorial/fifo.rs`,
//! a port of a LinearDafny queue), taken unchanged. The executable part
//! follows `spsc/src/lib.rs`: `push` and `pop` return at once when the
//! queue is full or empty, and the queue keeps one slot more than its
//! capacity.
//!
//! This is a transcription, not the shipped code. Verus has no model of
//! `std`'s atomics with orderings or of `UnsafeCell`: the slots are vstd's
//! `PCell`s, whose permission tokens the protocol hands from side to side,
//! and the indices are vstd's `AtomicUsize`, sequentially consistent, each
//! with a ghost token. The `Release`/`Acquire` orderings of the Rust code
//! have no counterpart, so a wrong ordering cannot be expressed here, let
//! alone found; `spsc/tests/loom.rs` checks those.
#![allow(unused_imports, non_snake_case)]

use std::sync::Arc;
use vstd::atomic_ghost::*;
use vstd::cell::CellId;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};
use vstd::map::*;
use vstd::modes::*;
use vstd::prelude::*;

verus! {

use verus_state_machines_macros::tokenized_state_machine;


pub enum ProducerState {
    Idle(nat),  // local copy of tail
    Producing(nat),
}

pub enum ConsumerState {
    Idle(nat),  // local copy of head
    Consuming(nat),
}

tokenized_state_machine!{FifoQueue<T> {
    fields {
        // IDs of the cells used in the ring buffer.
        // These are fixed throughout the protocol.

        #[sharding(constant)]
        pub backing_cells: Seq<CellId>,

        // All the stored permissions

        #[sharding(storage_map)]
        pub storage: Map<nat, PointsTo<T>>,

        // Represents the shared `head` field

        #[sharding(variable)]
        pub head: nat,

        // Represents the shared `tail` field

        #[sharding(variable)]
        pub tail: nat,

        // Represents the local state of the single-producer

        #[sharding(variable)]
        pub producer: ProducerState,

        // Represents the local state of the single-consumer

        #[sharding(variable)]
        pub consumer: ConsumerState,
    }

    pub open spec fn len(&self) -> nat {
        self.backing_cells.len()
    }
    pub open spec fn inc_wrap(i: nat, len: nat) -> nat {
        if i + 1 == len { 0 } else { i + 1 }
    }

    // Make sure the producer state and the consumer state aren't inconsistent.

    #[invariant]
    pub fn not_overlapping(&self) -> bool {
        match (self.producer, self.consumer) {
            (ProducerState::Producing(tail), ConsumerState::Idle(head)) => {
                Self::inc_wrap(tail, self.len()) != head
            }
            (ProducerState::Producing(tail), ConsumerState::Consuming(head)) => {
                head != tail
                && Self::inc_wrap(tail, self.len()) != head
            }
            (ProducerState::Idle(tail), ConsumerState::Idle(head)) => {
                true
            }
            (ProducerState::Idle(tail), ConsumerState::Consuming(head)) => {
                head != tail
            }
        }
    }

    // `head` and `tail` are in-bounds
    // shared `head` and `tail` fields agree with the ProducerState and ConsumerState

    #[invariant]
    pub fn in_bounds(&self) -> bool {
        0 <= self.head && self.head < self.len() &&
        0 <= self.tail && self.tail < self.len()
        && match self.producer {
            ProducerState::Producing(tail) => {
                self.tail == tail
            }
            ProducerState::Idle(tail) => {
                self.tail == tail
            }
        }
        && match self.consumer {
            ConsumerState::Consuming(head) => {
                self.head == head
            }
            ConsumerState::Idle(head) => {
                self.head == head
            }
        }
    }

    // Indicates whether we expect the cell at index `i` to be full based on
    // the values of the `head` and `tail`.

    pub open spec fn in_active_range(&self, i: nat) -> bool {
        // Note that self.head = self.tail means empty range
        0 <= i && i < self.len() && (
            if self.head <= self.tail {
                self.head <= i && i < self.tail
            } else {
                i >= self.head || i < self.tail
            }
        )
    }

    // Indicates whether we expect a cell to be checked out or not,
    // based on the producer/consumer state.

    pub open spec fn is_checked_out(&self, i: nat) -> bool {
        self.producer == ProducerState::Producing(i)
        || self.consumer == ConsumerState::Consuming(i)
    }

    // Predicate to determine that the state at cell index `i`
    // is correct. For each index, there are three possibilities:
    //
    //  1. No cell permission is stored
    //  2. Permission is stored; permission indicates a full cell
    //  3. Permission is stored; permission indicates an empty cell
    //
    // Which of these 3 possibilities we should be in depends on the
    // producer/consumer/head/tail state.

    pub open spec fn valid_storage_at_idx(&self, i: nat) -> bool {
        if self.is_checked_out(i) {
            // No cell permission is stored
            !self.storage.dom().contains(i)
        } else {
            // Permission is stored
            self.storage.dom().contains(i)

            // Permission must be for the correct cell:
            && self.storage.index(i).id() == self.backing_cells.index(i as int)

            && if self.in_active_range(i) {
                // The cell is full
                self.storage.index(i).is_init()
            } else {
                // The cell is empty
                self.storage.index(i).is_uninit()
            }
        }
    }

    #[invariant]
    pub fn valid_storage_all(&self) -> bool {
        forall|i: nat| 0 <= i && i < self.len() ==>
            self.valid_storage_at_idx(i)
    }

    init!{
        initialize(backing_cells: Seq<CellId>, storage: Map<nat, PointsTo<T>>) {
            // Upon initialization, the user needs to deposit _all_ the relevant
            // cell permissions to start with. Each permission should indicate
            // an empty cell.

            require(
                (forall|i: nat| 0 <= i && i < backing_cells.len() ==>
                    #[trigger] storage.dom().contains(i)
                    && storage.index(i).id() == backing_cells.index(i as int)
                    && storage.index(i).is_uninit())
            );
            require(backing_cells.len() > 0);

            init backing_cells = backing_cells;
            init storage = storage;
            init head = 0;
            init tail = 0;
            init producer = ProducerState::Idle(0);
            init consumer = ConsumerState::Idle(0);
        }
    }
    transition!{
        produce_start() {
            // In order to begin, we have to be in ProducerState::Idle.
            require(pre.producer is Idle);

            // We'll be comparing the producer's _local_ copy of the tail
            // with the _shared_ version of the head.
            let tail = pre.producer->Idle_0;
            let head = pre.head;

            assert(0 <= tail && tail < pre.backing_cells.len());

            // Compute the incremented tail, wrapping around if necessary.
            let next_tail = Self::inc_wrap(tail, pre.backing_cells.len());

            // We have to check that the buffer isn't full to proceed.
            require(next_tail != head);

            // Update the producer's local state to be in the `Producing` state.
            update producer = ProducerState::Producing(tail);

            // Withdraw ("check out") the permission stored at index `tail`.
            // This creates a proof obligation for the transition system to prove that
            // there is actually a permission stored at this index.
            withdraw storage -= [tail => let perm] by {
                assert(pre.valid_storage_at_idx(tail));
            };

            // The transition needs to guarantee to the client that the
            // permission they are checking out:
            //  (i) is for the cell at index `tail` (the IDs match)
            //  (ii) the permission indicates that the cell is empty
            assert(
                perm.id() == pre.backing_cells.index(tail as int)
                && perm.is_uninit()
            ) by {
                assert(!pre.in_active_range(tail));
                assert(pre.valid_storage_at_idx(tail));
            };
        }
    }

    transition!{
        // This transition is parameterized by the value of the permission
        // being inserted. Since the permission is being deposited
        // (coming from "outside" the system) we can't compute it as a
        // function of the current state, unlike how we did it for the
        // `produce_start` transition).
        produce_end(perm: PointsTo<T>) {
            // In order to complete the produce step,
            // we have to be in ProducerState::Producing.
            require(pre.producer is Producing);
            let tail = pre.producer->Producing_0;

            assert(0 <= tail && tail < pre.backing_cells.len());

            // Compute the incremented tail, wrapping around if necessary.
            let next_tail = Self::inc_wrap(tail, pre.backing_cells.len());

            // This time, we don't need to compare the `head` and `tail` - we already
            // check that, and anyway, we don't have access to the `head` field
            // for this transition. (This transition is supposed to occur while
            // modifying the `tail` field, so we can't do both.)

            // However, we _do_ need to check that the permission token being
            // checked in satisfies its requirements. It has to be associated
            // with the correct cell, and it has to be full.

            require(perm.id() == pre.backing_cells.index(tail as int)
              && perm.is_init());

            // Perform our updates. Update the tail to the computed value,
            // both the shared version and the producer's local copy.
            // Also, move back to the Idle state.
            update producer = ProducerState::Idle(next_tail);
            update tail = next_tail;

            // Check the permission back into the storage map.
            deposit storage += [tail => perm] by { assert(pre.valid_storage_at_idx(tail)); };
        }
    }

    transition!{
        consume_start() {
            // In order to begin, we have to be in ConsumerState::Idle.
            require(pre.consumer is Idle);

            // We'll be comparing the consumer's _local_ copy of the head
            // with the _shared_ version of the tail.
            let head = pre.consumer->Idle_0;
            let tail = pre.tail;

            assert(0 <= head && head < pre.backing_cells.len());

            // We have to check that the buffer isn't empty to proceed.
            require(head != tail);

            // Update the consumer's local state to be in the `Consuming` state.
            update consumer = ConsumerState::Consuming(head);

            // Withdraw ("check out") the permission stored at index `tail`.

            birds_eye let perm = pre.storage.index(head);
            withdraw storage -= [head => perm] by {
                assert(pre.valid_storage_at_idx(head));
            };

            assert(perm.id() == pre.backing_cells.index(head as int)) by {
                assert(pre.valid_storage_at_idx(head));
            };
            assert(perm.is_init()) by {
                assert(pre.in_active_range(head));
                assert(pre.valid_storage_at_idx(head));
            };
        }
    }

    transition!{
        consume_end(perm: PointsTo<T>) {
            require(pre.consumer is Consuming);
            let head = pre.consumer->Consuming_0;

            assert(0 <= head && head < pre.backing_cells.len());
            let next_head = Self::inc_wrap(head, pre.backing_cells.len());

            update consumer = ConsumerState::Idle(next_head);
            update head = next_head;

            require(perm.id() == pre.backing_cells.index(head as int)
              && perm.is_uninit());
            deposit storage += [head => perm] by { assert(pre.valid_storage_at_idx(head)); };
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, backing_cells: Seq<CellId>, storage: Map<nat, PointsTo<T>>) {
        assert forall|i: nat|
            0 <= i && i < post.len() implies post.valid_storage_at_idx(i)
        by {
            assert(post.storage.dom().contains(i));
            /*
            assert(
                post.storage.index(i).id() ==
                post.backing_cells.index(i)
            );
            assert(if post.in_active_range(i) {
                post.storage.index(i).value is Some
            } else {
                post.storage.index(i).value is None
            });*/
        }
    }

    //// Invariant proofs

    #[inductive(produce_start)]
    fn produce_start_inductive(pre: Self, post: Self) {
        let tail = pre.producer->Idle_0;
        assert(!pre.in_active_range(tail));
        match (post.producer, post.consumer) {
            (ProducerState::Producing(tail), ConsumerState::Idle(head)) => {
                assert(Self::inc_wrap(tail, post.len()) != head);
            }
            (ProducerState::Producing(tail), ConsumerState::Consuming(head)) => {
                assert(head != tail);
                assert(Self::inc_wrap(tail, post.len()) != head);
            }
            (ProducerState::Idle(tail), ConsumerState::Idle(head)) => {
            }
            (ProducerState::Idle(tail), ConsumerState::Consuming(head)) => {
                assert(head != tail);
            }
        }
        assert(forall|i| pre.valid_storage_at_idx(i) ==> post.valid_storage_at_idx(i));
    }

    #[inductive(produce_end)]
    fn produce_end_inductive(pre: Self, post: Self, perm: PointsTo<T>) {
        assert forall |i|
            pre.valid_storage_at_idx(i) implies
            post.valid_storage_at_idx(i)
        by {
            /*if post.is_checked_out(i) {
                assert(!post.storage.dom().contains(i));
            } else {
                assert(post.storage.dom().contains(i));
                assert(
                    post.storage.index(i).id() ==
                    post.backing_cells.index(i)
                );
                assert(if post.in_active_range(i) {
                    post.storage.index(i).value is Some
                } else {
                    post.storage.index(i).value is None
                });
            }*/
        }
    }

    #[inductive(consume_start)]
    fn consume_start_inductive(pre: Self, post: Self) {
        assert forall |i|
            pre.valid_storage_at_idx(i) implies post.valid_storage_at_idx(i)
        by { }
    }

    #[inductive(consume_end)]
    fn consume_end_inductive(pre: Self, post: Self, perm: PointsTo<T>) {
        let head = pre.consumer->Consuming_0;
        assert(post.storage.dom().contains(head));
        assert(
                post.storage.index(head).id() ==
                post.backing_cells.index(head as int)
            );
        assert(if post.in_active_range(head) {
                post.storage.index(head).is_init()
            } else {
                post.storage.index(head).is_uninit()
            });

        match (pre.producer, pre.consumer) {
            (ProducerState::Producing(tail), ConsumerState::Idle(head)) => {
                assert(pre.head != pre.tail);
            }
            (ProducerState::Producing(tail), ConsumerState::Consuming(head)) => {
                assert(pre.head != pre.tail);
            }
            (ProducerState::Idle(tail), ConsumerState::Idle(head)) => {
                assert(pre.head != pre.tail);
            }
            (ProducerState::Idle(tail), ConsumerState::Consuming(head)) => {
                assert(pre.head != pre.tail);
            }
        };

        assert(pre.head != pre.tail);
        assert(!post.is_checked_out(head));
        assert(post.valid_storage_at_idx(head));

        assert forall |i|
            pre.valid_storage_at_idx(i) implies post.valid_storage_at_idx(i)
        by { }
    }
}}
struct_with_invariants!{
    struct Queue<T> {
        slots: Vec<PCell<T>>,
        head: AtomicUsize<_, FifoQueue::head<T>, _>,
        tail: AtomicUsize<_, FifoQueue::tail<T>, _>,
        instance: Tracked<FifoQueue::Instance<T>>,
    }

    pub closed spec fn wf(&self) -> bool {
        predicate {
            &&& self.instance@.backing_cells().len() == self.slots@.len()
            &&& forall|i: int| #![trigger self.slots@.index(i)] 0 <= i && i < self.slots@.len() as int ==>
                self.instance@.backing_cells().index(i) == self.slots@.index(i).id()
        }

        invariant on head with (instance) is (v: usize, g: FifoQueue::head<T>) {
            &&& g.instance_id() == instance@.id()
            &&& g.value() == v as int
        }

        invariant on tail with (instance) is (v: usize, g: FifoQueue::tail<T>) {
            &&& g.instance_id() == instance@.id()
            &&& g.value() == v as int
        }
    }
}

impl<T> Queue<T> {
    fn next(&self, i: usize) -> (r: usize)
        requires
            i < self.slots@.len(),
        ensures
            r == FifoQueue::State::<T>::inc_wrap(i as nat, self.slots@.len() as nat),
    {
        if i + 1 == self.slots.len() { 0 } else { i + 1 }
    }
}

/// The sending side.
pub struct Producer<T> {
    queue: Arc<Queue<T>>,
    tail: usize,
    producer: Tracked<FifoQueue::producer<T>>,
}

impl<T> Producer<T> {
    pub closed spec fn wf(&self) -> bool {
        &&& (*self.queue).wf()
        &&& self.producer@.instance_id() == (*self.queue).instance@.id()
        &&& self.producer@.value() == ProducerState::Idle(self.tail as nat)
        &&& (self.tail as int) < (*self.queue).slots@.len()
    }
}

/// The receiving side.
pub struct Consumer<T> {
    queue: Arc<Queue<T>>,
    head: usize,
    consumer: Tracked<FifoQueue::consumer<T>>,
}

impl<T> Consumer<T> {
    pub closed spec fn wf(&self) -> bool {
        &&& (*self.queue).wf()
        &&& self.consumer@.instance_id() == (*self.queue).instance@.id()
        &&& self.consumer@.value() == ConsumerState::Idle(self.head as nat)
        &&& (self.head as int) < (*self.queue).slots@.len()
    }
}

/// A queue that holds up to `capacity` values.
pub fn channel<T>(capacity: usize) -> ((producer, consumer): (Producer<T>, Consumer<T>))
    requires
        capacity < usize::MAX,
    ensures
        producer.wf(),
        consumer.wf(),
{
    // One slot more than the capacity: it stays empty, so full and empty
    // look different.
    let mut slots = Vec::<PCell<T>>::new();
    let tracked mut perms = Map::<nat, PointsTo<T>>::tracked_empty();
    while slots.len() < capacity + 1
        invariant
            capacity < usize::MAX,
            slots@.len() <= capacity + 1,
            forall|j: nat|
                #![trigger( perms.dom().contains(j) )]
                #![trigger( slots@.index(j as int) )]
                #![trigger( perms.index(j) )]
                0 <= j && j < slots.len() as int ==> perms.dom().contains(j)
                    && slots@.index(j as int).id() == perms.index(j).id()
                    && perms.index(j).is_uninit(),
        decreases capacity + 1 - slots@.len(),
    {
        let ghost i = slots.len();
        let (cell, cell_perm) = PCell::empty();
        slots.push(cell);
        proof {
            perms.tracked_insert(i as nat, cell_perm.get());
        }
        assert(perms.dom().contains(i as nat));
        assert(slots@.index(i as int).id() == perms.index(i as nat).id());
    }
    let ghost cell_ids = Seq::<CellId>::new(slots@.len(), |i: int| slots@.index(i).id());
    let tracked (
        Tracked(instance),
        Tracked(head_token),
        Tracked(tail_token),
        Tracked(producer_token),
        Tracked(consumer_token),
    ) = FifoQueue::Instance::initialize(cell_ids, perms, perms);
    let tracked_inst: Tracked<FifoQueue::Instance<T>> = Tracked(instance.clone());
    let head = AtomicUsize::new(Ghost(tracked_inst), 0, Tracked(head_token));
    let tail = AtomicUsize::new(Ghost(tracked_inst), 0, Tracked(tail_token));
    let queue = Arc::new(Queue::<T> { instance: Tracked(instance), head, tail, slots });
    (
        Producer { queue: queue.clone(), tail: 0, producer: Tracked(producer_token) },
        Consumer { queue, head: 0, consumer: Tracked(consumer_token) },
    )
}

impl<T> Producer<T> {
    /// Appends `value`, or hands it back if the queue is full.
    pub fn push(&mut self, value: T) -> (r: Result<(), T>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let queue = &*self.queue;
        let next = queue.next(self.tail);
        let tracked perm: Option<PointsTo<T>>;
        let head = atomic_with_ghost!(&queue.head => load();
            returning head;
            ghost head_token => {
                perm = if head != next {
                    let tracked p = queue.instance.borrow().produce_start(&head_token, self.producer.borrow_mut());
                    Option::Some(p)
                } else {
                    Option::None
                };
            }
        );
        if head == next {
            return Err(value);
        }
        let tracked mut perm = perm.tracked_unwrap();
        // The slot is free: the consumer has moved past it.
        queue.slots[self.tail].put(Tracked(&mut perm), value);
        atomic_with_ghost!(&queue.tail => store(next); ghost tail_token => {
            queue.instance.borrow().produce_end(perm, perm, &mut tail_token, self.producer.borrow_mut());
        });
        self.tail = next;
        Ok(())
    }
}

impl<T> Consumer<T> {
    /// Takes the oldest value, if there is one.
    pub fn pop(&mut self) -> (r: Option<T>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let queue = &*self.queue;
        let tracked perm: Option<PointsTo<T>>;
        let tail = atomic_with_ghost!(&queue.tail => load();
            returning tail;
            ghost tail_token => {
                perm = if self.head != tail {
                    let tracked (_, Tracked(p)) = queue.instance.borrow().consume_start(&tail_token, self.consumer.borrow_mut());
                    Option::Some(p)
                } else {
                    Option::None
                };
            }
        );
        if self.head == tail {
            return None;
        }
        let tracked mut perm = perm.tracked_unwrap();
        let next = queue.next(self.head);
        // The slot is full: the producer has moved past it.
        let value = queue.slots[self.head].take(Tracked(&mut perm));
        atomic_with_ghost!(&queue.head => store(next); ghost head_token => {
            queue.instance.borrow().consume_end(perm, perm, &mut head_token, self.consumer.borrow_mut());
        });
        self.head = next;
        Some(value)
    }
}

} // verus!
