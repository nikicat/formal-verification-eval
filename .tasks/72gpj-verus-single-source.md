---
status: todo
tags: [rust, verus]
---
# Verus on the shipped `src/lib.rs`, not a copy

## Goal
`verus/lib.rs` is a hand-kept copy of the three functions of `src/lib.rs`,
and nothing checks that the two stay identical (EVALUATION.md, Findings
6). That breaks the report's own Recommendation 4. Annotate `src/lib.rs`
the way `src/interval_set.rs` is, so cargo, Aeneas and Verus build one
source, and delete the copy. If Aeneas or the spec tests rule that out,
add a CI check that the copy's executable code matches instead, and say
so in REPORT.md's drift table.
