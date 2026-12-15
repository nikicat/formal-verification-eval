//! The properties in `pbt/properties.rs`, against the fixed crate: every one
//! must hold, with both generators.

use playground as sut;

include!("../pbt/properties.rs");

#[test]
fn all_properties_hold() {
    for c in checks() {
        let run = c.run(2_000, 1);
        assert!(run.shrunk.is_none(), "{} ({}): {}", c.function, c.generator, run.shrunk.unwrap());
    }
}
