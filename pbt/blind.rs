// Property-based checks written from SPEC.md alone. See NOTES.md.

use sut::barrett::Barrett;
use sut::bst::Bst;
use sut::interval_set::IntervalSet;
use sut::montgomery::Montgomery;

const MAX: u32 = u32::MAX;

/// A u32 biased towards the places where integer code breaks: 0 and small
/// values, the top of the range, powers of two and their neighbours, and
/// uniformly random values.
fn edgy_u32() -> BoxedStrategy<u32> {
    prop_oneof![
        2 => 0u32..64,
        2 => (MAX - 63)..=MAX,
        2 => (0u32..32, -2i64..=2).prop_map(|(k, d)| ((1i64 << k) + d).clamp(0, MAX as i64) as u32),
        4 => any::<u32>(),
    ]
    .boxed()
}

// ---- isqrt ----

fn isqrt_input() -> BoxedStrategy<u32> {
    prop_oneof![
        3 => edgy_u32(),
        // Perfect squares and their neighbours, over the whole root range.
        3 => (0u64..=65535, -1i64..=1).prop_map(|(k, d)| ((k * k) as i64 + d).clamp(0, MAX as i64) as u32),
        // Roots near the top, where r*r and (r+1)^2 overflow 32 bits.
        2 => (65000u64..=65535, -2i64..=2).prop_map(|(k, d)| ((k * k) as i64 + d).clamp(0, MAX as i64) as u32),
    ]
    .boxed()
}

fn prop_isqrt(n: u32) -> Outcome {
    let r = sut::isqrt(n) as u64;
    let n64 = n as u64;
    prop_assert!(r * r <= n64, "isqrt({n}) = {r}: r*r > n");
    prop_assert!((r + 1) * (r + 1) > n64, "isqrt({n}) = {r}: (r+1)^2 <= n, not the largest");
    Ok(())
}

// ---- lower_bound ----

fn lower_bound_input() -> BoxedStrategy<(Vec<u32>, u32)> {
    let elems = prop_oneof![
        // Few distinct values: many repeats.
        3 => proptest::collection::vec(0u32..8, 0..40),
        2 => proptest::collection::vec(0u32..1000, 0..80),
        2 => proptest::collection::vec(edgy_u32(), 0..40),
        1 => proptest::collection::vec(any::<u32>(), 0..300),
    ];
    elems
        .prop_map(|mut v| {
            v.sort();
            v
        })
        .prop_flat_map(|v| {
            let mut xs: Vec<BoxedStrategy<u32>> = vec![edgy_u32(), (0u32..9).boxed()];
            if !v.is_empty() {
                // An element, or a neighbour of one.
                let v2 = v.clone();
                xs.push(
                    (0..v.len(), -1i64..=1)
                        .prop_map(move |(i, d)| (v2[i] as i64 + d).clamp(0, MAX as i64) as u32)
                        .boxed(),
                );
                xs.push(
                    (0..v.len())
                        .prop_map({
                            let v3 = v.clone();
                            move |i| v3[i]
                        })
                        .boxed(),
                );
            }
            (Just(v), proptest::strategy::Union::new(xs))
        })
        .boxed()
}

fn prop_lower_bound((a, x): (Vec<u32>, u32)) -> Outcome {
    let i = sut::lower_bound(&a, x);
    prop_assert!(i <= a.len(), "index {i} > len {}", a.len());
    let expected = a.iter().position(|&e| e >= x).unwrap_or(a.len());
    prop_assert!(i == expected, "lower_bound = {i}, expected first index with a[i] >= x: {expected}");
    Ok(())
}

// ---- Barrett ----

fn barrett_input() -> BoxedStrategy<(u32, Vec<u32>)> {
    let q = prop_oneof![
        3 => 2u32..100,
        2 => (1u32..32, -1i64..=1).prop_map(|(k, d)| ((1i64 << k) + d).clamp(2, MAX as i64) as u32),
        2 => (MAX - 100)..=MAX,
        1 => (1u32 << 31)..=MAX,
        3 => 2u32..=MAX,
    ];
    q.prop_flat_map(|q| {
        let x = prop_oneof![
            3 => edgy_u32(),
            // Multiples of q and their neighbours, including the largest ones.
            3 => (0u64..=(MAX as u64 / q as u64), -2i64..=2)
                .prop_map(move |(k, d)| ((k * q as u64) as i64 + d).clamp(0, MAX as i64) as u32),
            1 => ((MAX as u64 / q as u64).saturating_sub(3)..=(MAX as u64 / q as u64), 0u64..(q as u64))
                .prop_map(move |(k, r)| (k * q as u64 + r).min(MAX as u64) as u32),
        ];
        (Just(q), proptest::collection::vec(x, 1..8))
    })
    .boxed()
}

fn prop_barrett((q, xs): (u32, Vec<u32>)) -> Outcome {
    let b = Barrett::new(q);
    for x in xs {
        let r = b.reduce(x);
        prop_assert!(r == x % q, "Barrett({q}).reduce({x}) = {r}, expected {}", x % q);
    }
    Ok(())
}

// ---- Montgomery ----

const QMAX_M: u32 = (1u32 << 31) - 1;

fn montgomery_input() -> BoxedStrategy<(u32, Vec<u64>)> {
    let q = prop_oneof![
        3 => (1u32..50).prop_map(|k| 2 * k + 1),
        2 => (2u32..31).prop_map(|k| (1u32 << k) + 1),
        2 => (2u32..=31).prop_map(|k| ((1u64 << k) - 1) as u32),
        2 => (0u32..100).prop_map(|k| QMAX_M - 2 * k),
        3 => (1u32..(1u32 << 30)).prop_map(|k| 2 * k + 1),
    ];
    q.prop_flat_map(|q| {
        let top = (q as u64) << 32; // t < top
        let t = prop_oneof![
            2 => 0u64..1000,
            2 => (top - 1000.min(top))..top,
            2 => 0u64..top,
            // Multiples of q and their neighbours.
            2 => (0u64..(1u64 << 32), 0u64..3)
                .prop_map(move |(k, d)| (k * q as u64 + d).min(top - 1)),
            // Multiples of 2^32 and their neighbours.
            1 => (0u64..(q as u64), 0u64..3, any::<bool>())
                .prop_map(move |(k, d, down)| {
                    let base = k << 32;
                    if down { base.saturating_sub(d) } else { (base + d).min(top - 1) }
                }),
            1 => any::<u32>().prop_map(|x| x as u64),
        ];
        (Just(q), proptest::collection::vec(t, 1..8))
    })
    .boxed()
}

fn prop_montgomery((q, ts): (u32, Vec<u64>)) -> Outcome {
    let m = Montgomery::new(q);
    for t in ts {
        let r = m.reduce(t);
        prop_assert!(r < q, "Montgomery({q}).reduce({t}) = {r}, not < q");
        let lhs = ((r as u128) << 32) % q as u128;
        let rhs = t as u128 % q as u128;
        prop_assert!(lhs == rhs, "Montgomery({q}).reduce({t}) = {r}: r*2^32 mod q = {lhs}, t mod q = {rhs}");
    }
    Ok(())
}

// ---- IntervalSet ----

/// Endpoints from a few clusters, so that ranges overlap, touch and nest,
/// and near the top of the value range.
fn point() -> BoxedStrategy<u32> {
    prop_oneof![
        5 => 0u32..40,
        2 => (MAX - 40)..=MAX,
        1 => 1000u32..1040,
        1 => any::<u32>(),
    ]
    .boxed()
}

fn range_op() -> BoxedStrategy<(u32, u32)> {
    prop_oneof![
        6 => (point(), point()).prop_map(|(a, b)| if a <= b { (a, b) } else { (b, a) }),
        // Short ranges, as often adjacent as not.
        3 => (point(), 0u32..4).prop_map(|(a, l)| (a, a.saturating_add(l))),
        // Possibly empty or reversed.
        1 => (point(), point()),
    ]
    .boxed()
}

/// The canonical ranges of the set of x in some [a, b) of `ops`.
fn model_ranges(ops: &[(u32, u32)], member: impl Fn(u64) -> bool) -> Vec<(u64, u64)> {
    let mut pts: Vec<u64> = ops.iter().flat_map(|&(a, b)| [a as u64, b as u64]).collect();
    pts.sort();
    pts.dedup();
    let mut out: Vec<(u64, u64)> = Vec::new();
    for w in pts.windows(2) {
        let (p, q) = (w[0], w[1]);
        if member(p) {
            match out.last_mut() {
                Some(last) if last.1 == p => last.1 = q,
                _ => out.push((p, q)),
            }
        }
    }
    out
}

fn probes(ops: &[(u32, u32)], extra: &[u32]) -> Vec<u32> {
    let mut v = vec![0, 1, MAX - 1, MAX];
    for &(a, b) in ops {
        for p in [a, b] {
            v.push(p);
            v.push(p.wrapping_sub(1));
            v.push(p.wrapping_add(1));
        }
    }
    v.extend_from_slice(extra);
    v
}

// Added when moving this file into the repo: the real `Range` has no
// `Debug`, unlike the sandbox's stub, so ranges are printed as pairs.
fn pairs(rs: &[sut::interval_set::Range<u32>]) -> Vec<(u32, u32)> {
    rs.iter().map(|r| (r.lo, r.hi)).collect()
}

fn prop_interval_set((ops, extra): (Vec<(u32, u32)>, Vec<u32>)) -> Outcome {
    let mut s = IntervalSet::<u32>::new();
    prop_assert!(s.ranges().is_empty(), "new() is not empty: {:?}", pairs(s.ranges()));
    for n in 0..ops.len() {
        let (a, b) = ops[n];
        s.insert_range(a, b);
        let done = &ops[..=n];
        let member = |x: u64| done.iter().any(|&(a, b)| a as u64 <= x && x < b as u64);
        let rs = s.ranges();
        for (k, r) in rs.iter().enumerate() {
            prop_assert!(r.lo < r.hi, "after insert_range({a}, {b}): empty range {:?} at {k} in {:?}", (r.lo, r.hi), pairs(rs));
            if k + 1 < rs.len() {
                prop_assert!(r.hi < rs[k + 1].lo, "after insert_range({a}, {b}): ranges {k} and {} overlap or touch: {:?}", k + 1, pairs(rs));
            }
        }
        let got: Vec<(u64, u64)> = rs.iter().map(|r| (r.lo as u64, r.hi as u64)).collect();
        let want = model_ranges(done, member);
        prop_assert!(got == want, "after inserts {:?}: ranges {:?}, expected {:?}", done, got, want);
        for x in probes(done, &extra) {
            let c = s.contains(x);
            prop_assert!(c == member(x as u64), "after inserts {:?}: contains({x}) = {c}", done);
        }
    }
    Ok(())
}

fn interval_set_input() -> BoxedStrategy<(Vec<(u32, u32)>, Vec<u32>)> {
    (proptest::collection::vec(range_op(), 0..25), proptest::collection::vec(point(), 0..5)).boxed()
}

// ---- Bst ----

fn bst_input() -> BoxedStrategy<(Vec<u32>, Vec<u32>)> {
    let key = prop_oneof![4 => 0u32..30, 2 => edgy_u32(), 1 => any::<u32>()].boxed();
    let keys = prop_oneof![
        4 => proptest::collection::vec(key.clone(), 0..40),
        // Sorted and reverse-sorted runs: degenerate trees.
        1 => proptest::collection::vec(key.clone(), 0..40).prop_map(|mut v| { v.sort(); v }),
        1 => proptest::collection::vec(key.clone(), 0..40).prop_map(|mut v| { v.sort(); v.reverse(); v }),
    ];
    (keys, proptest::collection::vec(key, 0..10)).boxed()
}

fn prop_bst((keys, extra): (Vec<u32>, Vec<u32>)) -> Outcome {
    let mut t = Bst::new();
    let mut model = BTreeSet::new();
    let mut probe: Vec<u32> = vec![0, 1, MAX - 1, MAX];
    probe.extend_from_slice(&extra);
    for &k in &keys {
        probe.extend([k, k.wrapping_sub(1), k.wrapping_add(1)]);
    }
    for x in &probe {
        prop_assert!(!t.contains(*x), "empty tree contains {x}");
    }
    for (n, &k) in keys.iter().enumerate() {
        let fresh = t.insert(k);
        let want = model.insert(k);
        prop_assert!(fresh == want, "insert({k}) returned {fresh}, expected {want}, after inserting {:?}", &keys[..n]);
        for &x in &probe {
            let c = t.contains(x);
            prop_assert!(c == model.contains(&x), "after inserting {:?}: contains({x}) = {c}", &keys[..=n]);
        }
    }
    Ok(())
}

pub fn blind_checks() -> Vec<Check> {
    vec![
        check("isqrt", "blind", isqrt_input(), prop_isqrt),
        check("lower_bound", "blind", lower_bound_input(), prop_lower_bound),
        check("Barrett", "blind", barrett_input(), prop_barrett),
        check("Montgomery", "blind", montgomery_input(), prop_montgomery),
        check("IntervalSet", "blind", interval_set_input(), prop_interval_set),
        check("Bst", "blind", bst_input(), prop_bst),
    ]
}
