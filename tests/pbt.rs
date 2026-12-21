//! The properties in `pbt/properties.rs` and `pbt/blind.rs`, against the
//! fixed crate: every one must hold, with every generator. And the `isqrt` property against wrong
//! implementations, each of which it must reject: a property, like a spec,
//! can be weakened by an edit and still pass on correct code, and only
//! wrong code shows that it got weaker (see EVALUATION.md, "Spec drift,
//! measured").

use playground as sut;

include!("../pbt/properties.rs");
include!("../pbt/blind.rs");

#[test]
fn all_properties_hold() {
    for c in checks().into_iter().chain(blind_checks()) {
        let run = c.run(2_000, 1);
        assert!(run.shrunk.is_none(), "{} ({}): {}", c.function, c.generator, run.shrunk.unwrap());
    }
}

/// Wrong answers that each half of the property must reject: "always 0" and
/// "one too few" meet `r·r ≤ n` and break only `n < (r+1)²`; "one too
/// many" breaks only `r·r ≤ n`.
#[test]
fn property_rejects_wrong_isqrt() {
    let wrong: [(&str, fn(u32) -> u32); 3] = [
        ("always 0", |_| 0),
        ("one too few", |n| sut::isqrt(n).saturating_sub(1)),
        ("one too many", |n| sut::isqrt(n) + 1),
    ];
    for (name, f) in wrong {
        let mut runner = TestRunner::new_with_rng(Config::with_cases(2_000), TestRng::deterministic_rng(RngAlgorithm::ChaCha));
        let result = runner.run(&any::<u32>(), |n| isqrt_holds(f, n));
        assert!(result.is_err(), "the isqrt property accepts a wrong isqrt: {name}");
    }
}
