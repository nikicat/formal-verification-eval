# Rust -> Charon (LLBC) -> Aeneas (Lean) -> proofs.
#
#   make test     Rust unit tests
#   make extract  regenerate lean/*/{Types,Funs}.lean from the Rust crates
#   make verify   check the proofs in lean/Playground/Spec.lean, axioms included
#   make demo     the failing proof attempt on the buggy crate, and the bugs in Rust
#   make all      test + extract + verify
#
# For CI:
#   make check-fresh  the checked-in generated Lean matches the Rust code
#   make demo-check   the demo still fails, with exactly one error per known bug

export PATH := $(HOME)/.elan/bin:$(PATH)
LAKE := cd lean && lake

.PHONY: all test extract verify demo check-fresh demo-check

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

check-fresh: extract
	@git diff --exit-code -- lean/ || \
	  { echo "check-fresh: generated Lean is stale; run 'make extract' and commit" >&2; exit 1; }

DEMO_BUGS := 4
demo-check:
	@n=$$($(LAKE) build PlaygroundBuggy 2>&1 | grep -c '^error: .*scalar_tac failed'); \
	  echo "demo: $$n unprovable goals (expected $(DEMO_BUGS))"; test "$$n" -eq $(DEMO_BUGS)
