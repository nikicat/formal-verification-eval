# Rust -> Charon (LLBC) -> Aeneas (Lean) -> proofs.
#
#   make test     Rust unit tests
#   make extract  regenerate lean/*/{Types,Funs}.lean from the Rust crates
#   make verify   check the proofs in lean/Playground/Spec.lean, axioms included
#   make demo     the failing proof attempt on the buggy crate, and the bugs in Rust
#   make all      test + extract + verify
#
# Verus, on the annotated copy in verus/ (see README, "Aeneas vs Verus"):
#   make verus        verify verus/lib.rs
#   make verus-demo   verus/demo.rs, the buggy code: expected to fail
#
# For CI:
#   make check-fresh       the checked-in generated Lean matches the Rust code
#   make demo-check        the demo still fails, with exactly one error per known bug
#   make verus-demo-check  the same, for Verus

export PATH := $(HOME)/.elan/bin:$(PATH)
LAKE := cd lean && lake

.PHONY: all test extract verify demo check-fresh demo-check verus verus-demo verus-demo-check

all: test extract verify

test:
	cargo test
	cd demo && cargo test

extract:
	scripts/extract.sh
	scripts/extract.sh demo

verify:
	$(LAKE) build Playground
	@$(LAKE) env lean CheckAxioms.lean | tee /dev/stderr | \
	  (! grep -q sorryAx) || \
	  { echo "verify: a proof depends on sorry" >&2; exit 1; }

# Expected to fail: four unprovable goals, one per bug.
demo:
	-$(LAKE) build PlaygroundBuggy 2>&1 | grep -E -A30 '^error: .*scalar_tac' | grep -E '^error:|^⊢'
	cd demo && cargo run -q --example counterexamples
	cd demo && cargo run -q --release --example race

check-fresh: extract
	@git diff --exit-code -- lean/ || \
	  { echo "check-fresh: generated Lean is stale; run 'make extract' and commit" >&2; exit 1; }

DEMO_BUGS := 4
demo-check:
	@n=$$($(LAKE) build PlaygroundBuggy 2>&1 | grep -c '^error: .*scalar_tac failed'); \
	  echo "demo: $$n unprovable goals (expected $(DEMO_BUGS))"; test "$$n" -eq $(DEMO_BUGS)

VERUS_VERSION := $(shell cat verus/verus-version)
VERUS ?= $(HOME)/.local/share/verus/$(VERUS_VERSION)/verus-x86-linux/verus
VERUS_FLAGS := --crate-type=lib --expand-errors
VERUS_ERRORS := ^error: (possible arithmetic|invariant not satisfied|postcondition not satisfied|assertion failed|precondition not satisfied)

verus:
	$(VERUS) $(VERUS_FLAGS) verus/lib.rs

# Expected to fail: one error per bug (the four above, plus a race).
verus-demo:
	-$(VERUS) $(VERUS_FLAGS) verus/demo.rs

VERUS_DEMO_BUGS := 5
verus-demo-check:
	@n=$$($(VERUS) $(VERUS_FLAGS) verus/demo.rs 2>&1 | grep -c -E '$(VERUS_ERRORS)'); \
	  echo "verus demo: $$n errors (expected $(VERUS_DEMO_BUGS))"; test "$$n" -eq $(VERUS_DEMO_BUGS)
