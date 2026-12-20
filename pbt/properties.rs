// The specs of `src/` as proptest properties, for comparing property-based
// testing with the proofs. Not a module of its own: `tests/pbt.rs` includes
// it against the fixed crate, where every property must hold, and
// `demo/examples/pbt.rs` against the buggy one, to see which planted bug
// each property finds. The including file names the crate under test `sut`.
//
// Each property comes with two generators: `plain`, uniform over the input
// types, as one writes it without knowing where bugs hide; and `informed`,
// chosen knowing the domain (small key ranges so that keys repeat and
// ranges touch, edge values, the moduli the code is used with).

use proptest::prelude::*;
use proptest::test_runner::{Config, RngAlgorithm, TestCaseError, TestError, TestRng, TestRunner};
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::fmt::Debug;
use std::panic::{AssertUnwindSafe, catch_unwind};

type Outcome = Result<(), TestCaseError>;

// ---- isqrt: the largest r with r·r ≤ n ----

fn isqrt_prop(n: u32) -> Outcome {
    isqrt_holds(sut::isqrt, n)
}

/// The property for any implementation: `tests/pbt.rs` also runs it against
/// wrong ones, which it must reject (see `property_rejects_wrong_isqrt`).
fn isqrt_holds(isqrt: fn(u32) -> u32, n: u32) -> Outcome {
    let r = isqrt(n) as u64;
    prop_assert!(r * r <= n as u64 && (r + 1) * (r + 1) > n as u64, "isqrt({n}) = {r}");
    Ok(())
}

// ---- lower_bound: the first index whose element is ≥ x ----

fn lower_bound_prop((a, x): (Vec<u32>, u32)) -> Outcome {
    let r = sut::lower_bound(&a, x);
    prop_assert!(r <= a.len(), "lower_bound = {r} > len");
    prop_assert!(a[..r].iter().all(|&y| y < x) && a[r..].iter().all(|&y| y >= x), "lower_bound = {r}");
    Ok(())
}

fn sorted(v: Vec<u32>, x: u32) -> (Vec<u32>, u32) {
    let mut v = v;
    v.sort();
    (v, x)
}

// ---- Barrett: x mod q, for 1 < q ----

fn barrett_prop((q, x): (u32, u32)) -> Outcome {
    let r = sut::barrett::Barrett::new(q).reduce(x);
    prop_assert_eq!(r, x % q);
    Ok(())
}

// ---- Montgomery: t·2⁻³² mod q, for odd 1 < q < 2³¹ and t < q·2³² ----

fn montgomery_prop((q, t): (u32, u64)) -> Outcome {
    let r = sut::montgomery::Montgomery::new(q).reduce(t);
    let q128 = q as u128;
    prop_assert!(r < q && ((r as u128) << 32) % q128 == t as u128 % q128, "reduce({t}) = {r} mod {q}");
    Ok(())
}

fn with_t(q: u32) -> impl Strategy<Value = (u32, u64)> {
    (Just(q), 0..(q as u64) << 32)
}

// ---- IntervalSet: insert_range adds [a, b); the ranges stay non-empty,
// sorted, and neither overlap nor touch ----

fn interval_set_prop(ops: Vec<(u32, u32)>) -> Outcome {
    let mut s = sut::interval_set::IntervalSet::new();
    let mut model: Vec<(u32, u32)> = Vec::new();
    let mut probes = BTreeSet::new();
    for (a, b) in ops {
        s.insert_range(a, b);
        model.push((a, b));
        for p in [a, b] {
            probes.extend([p.saturating_sub(1), p, p.saturating_add(1)]);
        }
        let r = s.ranges();
        for (i, g) in r.iter().enumerate() {
            prop_assert!(g.lo < g.hi, "empty range {i}");
            if i + 1 < r.len() {
                prop_assert!(g.hi < r[i + 1].lo, "ranges {i} and {} overlap or touch", i + 1);
            }
        }
        for &x in &probes {
            let want = model.iter().any(|&(a, b)| a <= x && x < b);
            prop_assert_eq!(s.contains(x), want, "contains({})", x);
        }
    }
    Ok(())
}

// ---- Bst: a set, against BTreeSet ----

fn bst_prop(ops: Vec<(bool, u32)>) -> Outcome {
    let mut t = sut::bst::Bst::new();
    let mut model = BTreeSet::new();
    for (insert, k) in ops {
        if insert {
            prop_assert_eq!(t.insert(k), model.insert(k), "insert({})", k);
        } else {
            prop_assert_eq!(t.contains(k), model.contains(&k), "contains({})", k);
        }
    }
    for &k in &model {
        prop_assert!(t.contains(k), "lost {k}");
    }
    Ok(())
}

// ---- Running them ----

/// The result of running one property with one generator.
pub struct Run {
    /// Cases tried up to and including the first failure, if one failed.
    pub first_failure: Option<u64>,
    /// The counterexample after shrinking, and the failure message.
    pub shrunk: Option<String>,
    /// Every distinct failure seen, shrinking included, with digits removed:
    /// two bugs in one function show up as two kinds, though shrinking
    /// reports only one.
    pub kinds: BTreeSet<String>,
}

/// One property with one generator.
pub struct Check {
    pub function: &'static str,
    pub generator: &'static str,
    run: Box<dyn Fn(&mut TestRunner) -> Run>,
}

impl Check {
    /// Runs up to `cases` cases from `seed`.
    pub fn run(&self, cases: u32, seed: u64) -> Run {
        let config = Config { cases, failure_persistence: None, ..Config::default() };
        let mut bytes = [0u8; 32];
        bytes[..8].copy_from_slice(&seed.to_le_bytes());
        let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &bytes);
        (self.run)(&mut TestRunner::new_with_rng(config, rng))
    }
}

fn check<V: Debug + Clone + 'static>(
    function: &'static str,
    generator: &'static str,
    strategy: impl Strategy<Value = V> + Clone + 'static,
    prop: fn(V) -> Outcome,
) -> Check {
    let run = move |runner: &mut TestRunner| {
        let calls = Cell::new(0u64);
        let first = Cell::new(None);
        let kinds = RefCell::new(BTreeSet::new());
        let result = runner.run(&strategy, |v| {
            calls.set(calls.get() + 1);
            // A panic (overflow in a debug build, an index out of bounds)
            // is a failure too; count it here, before proptest sees it.
            let out = catch_unwind(AssertUnwindSafe(|| prop(v))).unwrap_or_else(|e| {
                let msg = e.downcast_ref::<&str>().map(|s| s.to_string())
                    .or_else(|| e.downcast_ref::<String>().cloned())
                    .unwrap_or_default();
                Err(TestCaseError::fail(format!("panic: {msg}")))
            });
            if let Err(e) = &out {
                if first.get().is_none() {
                    first.set(Some(calls.get()));
                }
                kinds.borrow_mut().insert(one_line(&e.to_string()).trim_start_matches("Case failed: ").to_string().replace(|c: char| c.is_ascii_digit(), ""));
            }
            out
        });
        let shrunk = match result {
            Err(TestError::Fail(why, v)) => Some(format!("{v:?}: {}", one_line(&why.to_string()))),
            Err(TestError::Abort(why)) => Some(format!("aborted: {why}")),
            Ok(()) => None,
        };
        Run { first_failure: first.get(), shrunk, kinds: kinds.into_inner() }
    };
    Check { function, generator, run: Box::new(run) }
}

/// A failure message without proptest's " at file:line" and line breaks.
fn one_line(why: &str) -> String {
    why.split(" at ").next().unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Every property, each with its plain and its informed generator.
pub fn checks() -> Vec<Check> {
    let ntt_primes = prop::sample::select(vec![3329u32, 7681, 12289, 40961, 8_380_417]);
    let edges = prop_oneof![Just(0u32), Just(1), Just(u32::MAX - 1), Just(u32::MAX)];
    vec![
        check("isqrt", "plain", any::<u32>(), isqrt_prop),
        check("isqrt", "informed", prop_oneof![edges.clone(), any::<u32>()], isqrt_prop),
        check("lower_bound", "plain",
            (prop::collection::vec(any::<u32>(), 0..20), any::<u32>()).prop_map(|(v, x)| sorted(v, x)),
            lower_bound_prop),
        check("lower_bound", "informed",
            (prop::collection::vec(0..10u32, 0..8), 0..12u32).prop_map(|(v, x)| sorted(v, x)),
            lower_bound_prop),
        check("Barrett", "plain", (2..=u32::MAX, any::<u32>()), barrett_prop),
        check("Barrett", "informed",
            (prop_oneof![ntt_primes.clone(), 2..=u32::MAX], prop_oneof![edges.clone(), any::<u32>()]),
            barrett_prop),
        check("Montgomery", "plain", (1..0x4000_0000u32).prop_flat_map(|k| with_t(2 * k + 1)), montgomery_prop),
        check("Montgomery", "informed", ntt_primes.prop_flat_map(with_t), montgomery_prop),
        check("IntervalSet", "plain",
            prop::collection::vec((any::<u32>(), any::<u32>()), 0..10), interval_set_prop),
        check("IntervalSet", "informed",
            prop::collection::vec((0..32u32, 0..32u32), 0..10), interval_set_prop),
        check("Bst", "plain", prop::collection::vec((any::<bool>(), any::<u32>()), 0..40), bst_prop),
        check("Bst", "informed", prop::collection::vec((any::<bool>(), 0..16u32), 0..40), bst_prop),
    ]
}
