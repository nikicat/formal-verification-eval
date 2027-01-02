# Rust -> Charon (LLBC) -> Aeneas (Lean) -> proofs.
#
#   make test     Rust unit tests
#   make extract  regenerate lean/*/{Types,Funs}.lean from the Rust crates
#   make verify   check the proofs in lean/Playground/Spec.lean, axioms included
#   make demo     the failing proof attempt on the buggy crate, and the bugs in Rust
#   make all      test + extract + verify
#
# Verus (see README, "Aeneas vs Verus"):
#   make verus        verify src/, annotated in place: the three functions and their
#                     spec checks, IntervalSet, Barrett, Montgomery, the BST
#   make verus-demo   verus/demo.rs, the buggy code: expected to fail
#
# Flux, on flux/ (see README, "Flux: refinement types"):
#   make flux-setup   build Flux at the commit in flux/flux-version (once, ~4 min)
#   make flux         refinement types on src/lib.rs, and two transcriptions
#   make flux-demo    flux/demo, the buggy code: expected to fail
#
# Gobra (Go), on go/ (see README, "Go: Gobra"):
#   make gobra        Go tests (with -race), then verify go/sorted and go/arith
#   make gobra-z3     install the Z3 that go/z3-version names, which Gobra runs with
#   make gobra-demo   go/demo, the buggy code and a racy insert: expected to fail
#
# Property-based testing (see README, "Property-based testing"):
#   make pbt-demo        proptest against the planted bugs: which are found
#   make plausible-demo  Plausible on the extracted buggy Lean: expected to fail
#
# A proved model plus differential testing, model/ (see README, "A proved model"):
#   make model              build the Lean model of IntervalSet, check its proofs' axioms
#   make differential       the Rust IntervalSet against the compiled model
#   make differential-demo  the planted interval-set bug, against the model
#   make go-pbt-demo     rapid and Go's fuzzer against go/demo's planted bugs
#
# A lock-free ring buffer, spsc/ (see README, "Concurrency without a lock"):
#   make loom        every interleaving of spsc/, under loom's memory model
#   make spsc-demo   the planted bugs, against loom, a stress test and Verus
#   make reservations-loom    the reservation service of ts/ in Rust, under loom
#   make reservations-stress  its planted bugs, against a stress test on real threads
#   (make test runs its tests; make verus proves its transcription, verus/spsc.rs)
#
# TypeScript, ts/ (see README, "TypeScript"):
#   make ts-setup  fetch LemmaScript and Velvet (pinned), npm packages, Mathlib's cache
#   make ts        tests, type check, the LemmaScript proofs (Lean, Dafny), the tla-ts models
#   make ts-demo   ts/demo, the planted interval-set and reservation bugs: expected to fail
#   make ts-db     start Postgres in a container; ts-db-stop stops it
#   make ts-db-check  the orders races on Postgres, per isolation level

# For CI:
#   make check-fresh       the checked-in generated Lean matches the Rust code
#   make demo-check        the demo still fails, with exactly one error per known bug
#   make verus-demo-check  the same, for Verus
#   make flux-demo-check   the same, for Flux, and it still accepts what it cannot see
#   make gobra-demo-check  the same, for Gobra
#   make loom-demo-check   loom still reports both planted bugs of spsc/
#   make ts-demo-check     every tool still finds each bug planted in ts/demo
#   make differential-demo-check  the model still finds the planted interval-set bug
#   make blood-setup       install the Blood release that blood/blood-version names
#   make blood             the Blood port (blood/fv): unit tests, properties, the pump in every state
#   make blood-demo        the Blood properties against the planted bugs (blood/demo), 20 runs each
#   make blood-demo-check  the Blood demo still finds the planted bugs it found
#   make check-trusted     no verifier escape hatches (trusted, assume, sorry…) in verified code
#   make spec-mutations    weaken each spec in turn, see which checks notice (~1 h; not in CI)
#   make report-page       the one-page summary of REPORT.md, in target/report-page/

export PATH := $(HOME)/.elan/bin:$(PATH)
# The checks below match a tool's output with `grep PATTERN >/dev/null`, not
# `grep -q`: `-q` stops reading at the first match, and a tool that writes
# after it gets a broken pipe. Verus then aborts ("Aborted (core dumped)",
# exit 134); others die of SIGPIPE before cleaning up.
LAKE := cd lean && lake

.PHONY: flux flux-setup flux-demo flux-demo-check all test extract verify demo check-fresh demo-check verus verus-demo verus-demo-check ts-db ts-db-stop ts-db-check \
  gobra gobra-z3 gobra-demo gobra-demo-check goose-tools goose-gen goose goose-demo goose-demo-check model differential differential-demo differential-demo-check check-trusted spec-mutations report-page pbt-demo plausible-demo go-pbt-demo \
  loom loom-demo-check spsc-demo reservations-loom reservations-stress ts-setup ts ts-demo ts-demo-check \
  blood-setup blood-fetch blood blood-demo blood-demo-check

all: test extract verify

check-trusted:
	scripts/check-trusted.sh

spec-mutations:
	scripts/spec-mutations.py

report-page:
	scripts/report-page/gen.py

test:
	cargo test
	cd demo && cargo test
	cd spsc && cargo test

extract:
	scripts/extract.sh
	scripts/extract.sh demo
	scripts/extract.sh idioms

verify:
	$(LAKE) build Playground Idioms
	@$(LAKE) env lean CheckAxioms.lean | tee /dev/stderr | \
	  (! grep -q sorryAx) || \
	  { echo "verify: a proof depends on sorry" >&2; exit 1; }

# Expected to fail: eight unprovable goals, one per bug.
demo:
	-$(LAKE) build PlaygroundBuggy 2>&1 | grep -E -A30 '^error: .*(scalar_tac|order|nlinarith|linear_combination) failed' | grep -E '^error:|^⊢'
	cd demo && cargo run -q --example counterexamples
	cd demo && cargo run -q --release --example race

pbt-demo:
	cd demo && cargo run -q --example pbt 2>/dev/null

plausible-demo:
	-$(LAKE) build PlaygroundBuggy.Funs && lake env lean PlaygroundBuggy/Plausible.lean

go-pbt-demo:
	cd go && go run ./demo/pbt

MODEL_LAKE := cd model && lake

model:
	$(MODEL_LAKE) build
	@$(MODEL_LAKE) env lean CheckAxioms.lean | tee /dev/stderr | \
	  (! grep -q sorryAx) || \
	  { echo "model: a proof depends on sorry" >&2; exit 1; }

differential: model
	cargo test -q --test differential -- --ignored

DIFFERENTIAL_DEMO := cd demo && cargo run -q --release --example differential

differential-demo: model
	$(DIFFERENTIAL_DEMO)

# Comparing the ranges with the informed generator must find the planted
# bug in every run.
differential-demo-check: model
	@$(DIFFERENTIAL_DEMO) | grep '^| IntervalSet vs model, ranges | informed | 20/20 |' >/dev/null && \
	  echo "differential demo: the model finds the planted interval-set bug"

check-fresh: extract
	@git diff --exit-code -- lean/ || \
	  { echo "check-fresh: generated Lean is stale; run 'make extract' and commit" >&2; exit 1; }

DEMO_BUGS := 8
demo-check:
	@n=$$($(LAKE) build PlaygroundBuggy 2>&1 | grep -c -E '^error: .*(scalar_tac|order|nlinarith|linear_combination) failed'); \
	  echo "demo: $$n unprovable goals (expected $(DEMO_BUGS))"; test "$$n" -eq $(DEMO_BUGS)

VERUS_VERSION := $(shell cat verus/verus-version)
VERUS ?= $(HOME)/.local/share/verus/$(VERUS_VERSION)/verus-x86-linux/verus
VERUS_FLAGS := --crate-type=lib --expand-errors
VERUS_ERRORS := ^error: (possible arithmetic|invariant not satisfied|postcondition not satisfied|assertion failed|precondition not satisfied|.bit_vector. assertion not satisfied)

verus:
	$(VERUS) $(VERUS_FLAGS) src/lib.rs
	$(VERUS) $(VERUS_FLAGS) idioms/src/lib.rs
	$(VERUS) $(VERUS_FLAGS) verus/spsc.rs
	$(VERUS) $(VERUS_FLAGS) verus/bst_loop.rs
	$(VERUS) $(VERUS_FLAGS) verus/reservations.rs

# Expected to fail: one error per bug (the eight above, plus a race).
verus-demo:
	-$(VERUS) $(VERUS_FLAGS) verus/demo.rs
	-$(VERUS) $(VERUS_FLAGS) verus/demo_reservations.rs 2>&1 | grep -E -A3 '$(VERUS_ERRORS)'

VERUS_DEMO_BUGS := 9
verus-demo-check:
	@n=$$($(VERUS) $(VERUS_FLAGS) verus/demo.rs 2>&1 | grep -c -E '$(VERUS_ERRORS)'); \
	  echo "verus demo: $$n errors (expected $(VERUS_DEMO_BUGS))"; test "$$n" -eq $(VERUS_DEMO_BUGS)
	@n=$$($(VERUS) $(VERUS_FLAGS) verus/demo_spsc.rs 2>&1 | grep -c '^error\[E0382\]'); \
	  echo "verus spsc demo: $$n errors (expected 1)"; test "$$n" -eq 1
	@$(VERUS) $(VERUS_FLAGS) verus/demo_reservations.rs 2>&1 | grep '^verification results:: [0-9]* verified, 3 errors$$' >/dev/null && \
	  echo "verus reservations demo: one failed function per planted bug (3)"

# loom builds with --cfg loom, in its own target directory so that it does
# not rebuild the normal one.
LOOM := cd spsc && RUSTFLAGS="--cfg loom" CARGO_TARGET_DIR=../target/loom cargo test -q --release --test loom

loom:
	$(LOOM)

# The reservation service of ts/src/reservations.ts in Rust: every
# interleaving of two handlers, for every pair of handler kinds, under loom;
# the planted_* tests pass when loom finds their bug. LOOM_HANDLERS=3 runs
# every triple instead: with LOOM_MAX_PREEMPTIONS=2, ~25 s; with 3, ~100 s;
# without a bound, one triple alone ran for over 4 minutes.
RESERVATIONS_LOOM := cd reservations && RUSTFLAGS="--cfg loom" CARGO_TARGET_DIR=../target/loom cargo test -q --release --test loom

reservations-loom:
	$(RESERVATIONS_LOOM) -- --nocapture

reservations-stress:
	cd reservations && cargo run -q --release --example stress

# The planted bugs, each in its own run: a failure in loom aborts the test
# process.
LOOM_PLANTED := planted_early_tail planted_relaxed_tail

# Expected to fail: loom reports each planted bug, the stress test only the
# early tail, and Verus rejects the early tail (the other cannot be written).
spsc-demo:
	-for t in $(LOOM_PLANTED); do echo "loom, $$t:"; \
	  ($(LOOM) -- --ignored --exact $$t 2>&1 | grep -m1 'Causality violation'); done
	cd spsc && cargo run -q --release --example stress
	-$(VERUS) $(VERUS_FLAGS) verus/demo_spsc.rs 2>&1 | grep -A6 '^error\[E0382\]'

loom-demo-check:
	@n=0; for t in $(LOOM_PLANTED); do \
	  ($(LOOM) -- --ignored --exact $$t 2>&1 | grep 'Causality violation' >/dev/null) && n=$$((n + 1)); done; \
	  echo "loom: $$n planted bugs reported (expected 2)"; test "$$n" -eq 2

# Flux, built from source: its dated releases are deleted after 30 days.
# FLUX_HOME is where Flux looks for its own files, and where flux-setup
# installs them.
FLUX_VERSION := $(shell cat flux/flux-version)
export FLUX_HOME ?= $(HOME)/.local/share/flux/$(FLUX_VERSION)
# A limit per function, in seconds: a nonlinear goal can run forever.
CARGO_FLUX := PATH="$(FLUX_HOME)/sysroot/bin:$$PATH" FLUXFLAGS=-Ffixpoint-timeout=60 cargo flux
# The functions Flux must have checked. A pattern in Cargo.toml's `include`
# that matches nothing is not an error, so a renamed function would
# silently be skipped.
FLUX_CHECKED := 13

flux-setup:
	scripts/flux-setup.sh

# `touch`: cargo does not repeat the summary of an unchanged crate.
flux:
	cd flux && cargo test -q --locked --lib tests::
	@touch flux/src/lib.rs; cd flux && out=$$($(CARGO_FLUX) 2>&1); s=$$?; printf '%s\n' "$$out"; test $$s -eq 0 && \
	  { printf '%s\n' "$$out" | grep -q ' functions processed: $(FLUX_CHECKED) checked;' || \
	  { echo "flux: expected $(FLUX_CHECKED) functions checked" >&2; exit 1; }; }

flux-demo:
	-@touch flux/demo/src/lib.rs; cd flux/demo && $(CARGO_FLUX) 2>&1 | sed -n '/^error/,$$p'

flux-demo-check:
	scripts/flux-demo-check.sh

# Gobra runs from its container image (it ships no binaries), pinned by
# digest: v26.09. CONTAINER can be docker or podman.
CONTAINER ?= docker
GOBRA_IMAGE ?= ghcr.io/viperproject/gobra@sha256:5e96431b06c2e6209aa767df9153bb4cf8b2620598598f1d7d3f3a74c09c14f9
# --backend CARBON: Gobra's default backend (Silicon) times out on Isqrt:
# it forces Z3's legacy arithmetic solver, which regressed in the Z3 4.16.0
# of v26.09 (see README); not retried with Z3 5. --noStreamErrors: with
# Carbon, errors are printed only at the end.
GOBRA_FLAGS := --overflow --backend CARBON --noStreamErrors \
  --projectRoot /work -m github.com/nikicat/formal-verification-eval/go -I /work
# A time limit per goal, with retries (see scripts/boogie-time-limit.sh):
# without one, a goal Z3 cannot refute runs forever. A timeout is reported
# as an internal error that names the function ("Verification of
# 'F_..._F' timed out"), with no line. The demo has a goal that must time
# out, so it gets one shorter try.
# The image's Z3 4.16.0 segfaults on some nonlinear goals (EVALUATION.md,
# "Z3 crashes"), so the Z3 of go/z3-version is mounted over it.
GOBRA_Z3_HOME ?= $(HOME)/.local/share/z3/$(shell cat go/z3-version)
GOBRA_RUN = $(CONTAINER) run --rm -v $(CURDIR)/go:/work:Z \
  -v $(CURDIR)/scripts/boogie-time-limit.sh:/boogie-time-limit.sh:Z \
  -v $(GOBRA_Z3_HOME)/z3:/usr/bin/z3:Z \
  -e BOOGIE_TIME_LIMIT=$(1) -e BOOGIE_TRIES=$(2) $(GOBRA_IMAGE) \
  $(GOBRA_FLAGS) --boogieExe /boogie-time-limit.sh
GOBRA := $(call GOBRA_RUN,120,3)
GOBRA_DEMO := $(call GOBRA_RUN,60,1)
GOBRA_ERRORS := ERROR viper.gobra.Gobra - \t<
GOBRA_TIMEOUT := Verification of '(NewMontgomery|NewBarrett)_[0-9a-f]*_F' timed out

gobra-z3:
	Z3_HOME=$(GOBRA_Z3_HOME) scripts/z3-setup.sh

gobra: gobra-z3
	cd go && go vet ./... && go test -race ./...
	$(GOBRA) -p /work/sorted
	$(GOBRA) -p /work/arith

# Expected to fail: one error per bug (the four original ones, a race, and
# Barrett's rounded-up m), plus a timeout for the three-step Montgomery.
gobra-demo: gobra-z3
	-$(GOBRA_DEMO) -p /work/demo 2>&1 | grep -P -A1 "$(GOBRA_ERRORS)|$(GOBRA_TIMEOUT)"
	cd go && go run ./demo/race

# Seven findings: an error at its line for each of the five bugs of
# demo.go; for Barrett's, the error at its line or a timeout of NewBarrett
# (with Z3 5, Z3 neither refutes nor gives up on that false nonlinear goal
# within the limit in about two runs in three); and a timeout of the
# three-step NewMontgomery. A timeout anywhere else fails the check. Two
# attempts: a goal that should fail at once sometimes takes longer than
# the limit instead (see scripts/boogie-time-limit.sh).
GOBRA_DEMO_FINDINGS := 7
gobra-demo-check: gobra-z3
	@for try in 1 2; do \
	  out=$$($(GOBRA_DEMO) -p /work/demo 2>&1); \
	  n=$$(printf '%s\n' "$$out" | grep -c -P '$(GOBRA_ERRORS)'); \
	  t=$$(printf '%s\n' "$$out" | grep -c -P "^stdin.bpl.*$(GOBRA_TIMEOUT)"); \
	  m=$$(printf '%s\n' "$$out" | grep -c -P "^stdin.bpl.*Verification of 'NewMontgomery_"); \
	  echo "gobra demo: $$n errors and $$t timeouts (expected $(GOBRA_DEMO_FINDINGS) in all, one of them NewMontgomery's timeout)"; \
	  test $$((n + t)) -eq $(GOBRA_DEMO_FINDINGS) && test "$$m" -eq 1 && exit 0; \
	  printf '%s\n' "$$out" | grep -E 'timed out after|Boogie program verifier finished' | sort -u | sed 's/^/  /'; \
	done; exit 1

# Goose and Perennial (perennial/). The first `lake build` builds Perennial
# itself: about 13 minutes, 57 CPU-minutes.
GOOSE_LAKE := cd perennial && lake
GOOSE_BIN := $(CURDIR)/perennial/.lake/bin
GOOSE_ROOT := -lean-root github.com/nikicat/formal-verification-eval/go=FvEval
GOOSE_PKGS := ./sorted ./intervalset ./arith ./demo ./demo/intervalset ./demo/pr1

# goose and proofgen, from the Perennial revision that perennial/lakefile.toml pins.
goose-tools:
	$(GOOSE_LAKE) env true # fetches the pinned packages, if missing
	cd perennial/.lake/packages/perennial && \
	  GOBIN=$(GOOSE_BIN) go install ./goose/cmd/goose ./goose/cmd/proofgen

# Translate go/ again, into perennial/FvEval/Code and FvEval/GeneratedProof.
goose-gen:
	cd go && $(GOOSE_BIN)/goose -out ../perennial/FvEval/Code $(GOOSE_ROOT) $(GOOSE_PKGS)
	cd go && $(GOOSE_BIN)/proofgen -out ../perennial/FvEval/GeneratedProof \
	  -configdir ../perennial/FvEval/Code $(GOOSE_ROOT) $(GOOSE_PKGS)

goose:
	$(GOOSE_LAKE) build
	@$(GOOSE_LAKE) env lean CheckAxioms.lean | tee /dev/stderr | \
	  (! grep -q sorryAx) || \
	  { echo "goose: a proof depends on sorry" >&2; exit 1; }

# Expected to fail: one error per planted bug of go/demo, go/demo/intervalset
# and go/demo/pr1, each on a line marked ✗.
goose-demo:
	-$(GOOSE_LAKE) build FvEval.Demo 2>&1 | grep -A12 '^error: FvEval/Demo'

goose-demo-check:
	scripts/goose-demo-check.sh 7

# TypeScript. NODE_ENV=production would make npm skip the dev dependencies,
# which are all there is.
TS_LAKE := cd ts && lake
TS_NPX := cd ts && npx --no-install
DAFNY_VERSION := 4.11.0
DAFNY_DIR ?= $(HOME)/.local/share/dafny/$(DAFNY_VERSION)/dafny
TS_RESERVATION_BUGS := lostUpdate reservationFirst noCompensation
TS_DAFNY := cd ts && PATH="$(DAFNY_DIR):$$PATH" npx --no-install lsc check --backend=dafny

ts-setup:
	ts/scripts/vendor.sh
	cd ts && npm ci --include=dev --no-fund --no-audit
	$(TS_LAKE) exe cache get
	test -x $(DAFNY_DIR)/dafny || { mkdir -p $(DAFNY_DIR)/.. && cd $(DAFNY_DIR)/.. && \
	  gh release download v$(DAFNY_VERSION) -R dafny-lang/dafny -p '*x64-ubuntu-22.04.zip' && unzip -q dafny-*.zip; }

# The files lsc writes: Lean definitions and specs, Dafny (the merged .dfy
# also holds hand-written proof), and the runtime guard.
TS_GENERATED = $(wildcard $(addprefix ts/src/*,$(TS_GEN_SUFFIXES)) $(addprefix ts/demo/*,$(TS_GEN_SUFFIXES)))
TS_GEN_SUFFIXES := .def.lean .types.lean .spec.lean .dfy.gen .dfy .guarded.ts
TS_GEN_SNAPSHOT := ts/.lake/gen-snapshot

# lsc regenerates the Lean and Dafny of src/ and demo/; regenerating must
# change nothing. The generated files are compared with a snapshot taken
# just before, not with git, so uncommitted hand-written edits do not count.
ts:
	cd ts && npm test
	$(TS_NPX) tsc --noEmit -p .
	@rm -rf $(TS_GEN_SNAPSHOT) && mkdir -p $(TS_GEN_SNAPSHOT) && \
	  cp --parents $(TS_GENERATED) $(TS_GEN_SNAPSHOT)/
	$(TS_NPX) lsc gen --backend=lean src/intervalSet.ts
	$(TS_NPX) lsc gen --backend=lean demo/intervalSet.ts
	$(TS_NPX) lsc gen --backend=dafny src/intervalSet.ts
	$(TS_NPX) lsc gen --backend=dafny demo/intervalSet.ts
	$(TS_NPX) lsc gen --backend=dafny src/stock.ts
	$(TS_NPX) lsc gen --backend=dafny src/arith.contract.ts
	for f in arith bst; do ($(TS_NPX) lsc gen --backend=dafny src/$$f.ts) && \
	  ($(TS_NPX) lsc gen --backend=dafny demo/$$f.ts) || exit 1; done
	$(TS_NPX) lsc guard src/intervalSet.ts
	sed -i 's#"\./intervalSet\.js"#"./intervalSet.ts"#' ts/src/intervalSet.guarded.ts
	@stale=0; for f in $(TS_GENERATED); do \
	  cmp -s "$$f" "$(TS_GEN_SNAPSHOT)/$$f" || { diff -u "$(TS_GEN_SNAPSHOT)/$$f" "$$f"; stale=1; }; \
	  done; test $$stale -eq 0 || \
	  { echo "ts: generated Lean, Dafny or guard is stale; run 'make ts' and commit" >&2; exit 1; }
	$(TS_LAKE) build
	@$(TS_LAKE) env lean Axioms.lean | tee /dev/stderr | \
	  (! grep -q sorryAx) || \
	  { echo "ts: a proof depends on sorry" >&2; exit 1; }
	$(TS_DAFNY) src/intervalSet.ts
	$(TS_DAFNY) src/stock.ts
	$(TS_DAFNY) src/arith.ts
	$(TS_DAFNY) src/arith.contract.ts
	$(TS_DAFNY) src/bst.ts
	$(TS_NPX) tla src/intervalSet.tla.ts
	$(TS_NPX) tla src/arith.tla.ts
	@# Wrong isqrts, which the invariant must reject: a violation is the pass.
	@($(TS_NPX) tla src/arith.wrong.tla.ts) 2>&1 | grep 'Invariant someWrongAccepted is violated' >/dev/null; s=$$?; \
	  rm -f ts/src/*_TTrace_*; test $$s -eq 0 || \
	  { echo "tla-ts: the isqrt invariant accepts a wrong isqrt" >&2; exit 1; }; \
	  echo "tla-ts: the isqrt invariant rejects every wrong isqrt"
	$(TS_NPX) tla src/bst.tla.ts
	$(TS_NPX) tla src/pump.tla.ts
	$(TS_NPX) tla src/reservations.tla.ts
	ts/scripts/orders-models.sh

# Expected to fail: tla-ts finds a two-step trace, and the proof of src/ does
# not go through on demo/.
ts-demo:
	-$(TS_NPX) tla demo/intervalSet.tla.ts 2>&1 | sed -n '/^Error/,/^[0-9]* states generated/p'
	-$(TS_LAKE) build Demo 2>&1 | grep -A8 '^error: demo'
	-$(TS_DAFNY) demo/intervalSet.ts 2>&1 | grep -A3 'Error:'
	-cd ts && node demo/reservations.ts
	-cd ts && node demo/conformance.ts
	-for b in $(TS_RESERVATION_BUGS); do echo "-- $$b"; \
	  ($(TS_NPX) tla demo/reservations.$$b.tla.ts) 2>&1 | sed -n '/^Error/,/^[0-9]* states generated/p'; done
	-$(TS_DAFNY) demo/arith.ts 2>&1 | grep -A1 'Error:'
	-$(TS_DAFNY) demo/bst.ts 2>&1 | grep -A1 'Error:'
	-for b in isqrt barrett montgomery; do echo "-- $$b"; \
	  ($(TS_NPX) tla demo/arith.$$b.tla.ts) 2>&1 | grep -E 'violated|never ends|No error'; done
	-$(TS_NPX) tla demo/bst.tla.ts 2>&1 | sed -n '/^Error/,/^[0-9]* states generated/p'
	-$(TS_NPX) tla demo/pump.tla.ts 2>&1 | sed -n '/^Error/,/^[0-9]* states generated/p'
	-cd ts && node demo/ports.pbt.ts
	rm -f ts/demo/*_TTrace_*

# Postgres for the cross-process races of ts/src/orders.ts, from its
# image pinned by digest; ts-db-check runs them (CI uses a service container).
PG_IMAGE := docker.io/library/postgres@sha256:8b91ad9fee480dd9c050dd82285299bd6922db2a7cf19afb00fdb936ec561ce5
ts-db:
	$(CONTAINER) run -d --rm --name fv-pg -e POSTGRES_PASSWORD=fv -p 127.0.0.1:55432:5432 $(PG_IMAGE)
	until $(CONTAINER) exec fv-pg pg_isready -q; do sleep 1; done

ts-db-stop:
	$(CONTAINER) stop fv-pg

ts-db-check:
	cd ts && node demo/orders.ts
	@# The model of the isolation levels against Postgres, statement by statement.
	cd ts && node src/orders.conformance.ts

ts-demo-check:
	@$(TS_NPX) tla demo/intervalSet.tla.ts 2>&1 | grep 'Invariant matchesBitmap is violated' >/dev/null && \
	  echo "ts demo: tla-ts reports the bug"; s=$$?; rm -f ts/demo/*_TTrace_*; test $$s -eq 0
	@n=$$($(TS_LAKE) build Demo 2>&1 | grep -c '^error: demo/demoIntervalSet.proof.lean'); \
	  echo "ts demo: $$n Lean errors (expected at least 1)"; test "$$n" -ge 1
	@n=$$($(TS_DAFNY) demo/intervalSet.ts 2>&1 | grep -c 'Error:'); \
	  echo "ts demo: $$n Dafny errors (expected 1)"; test "$$n" -eq 1
	@cd ts && node demo/reservations.ts >/dev/null && \
	  echo "ts demo: fast-check's scheduler finds every reservation bug"
	@cd ts && node demo/conformance.ts >/dev/null && \
	  echo "ts demo: the conformance check catches a bug planted in only the code or only the model"
	@for b in $(TS_RESERVATION_BUGS); do \
	  ($(TS_NPX) tla demo/reservations.$$b.tla.ts) 2>&1 | grep 'Invariant conserved is violated' >/dev/null || \
	  { echo "ts demo: tla-ts misses $$b" >&2; rm -f ts/demo/*_TTrace_*; exit 1; }; done; \
	  rm -f ts/demo/*_TTrace_*; echo "ts demo: tla-ts finds every reservation bug"
	@# The declarations that fail, not the errors: a false goal fails as one
	@# error, several or a time-out, by prover build (ts/scripts/dafny-failing.py).
	@f=$$($(TS_DAFNY) demo/arith.ts 2>&1 | python3 scripts/dafny-failing.py demo/arith.dfy | tr '\n' ' '); \
	  echo "ts demo: Dafny fails $$f in arith (expected isqrt, Barrett's barrettM_ensures, Montgomery's QinvCorrect)"; \
	  test "$$f" = "QinvCorrect barrettM_ensures isqrt "
	@n=$$($(TS_DAFNY) demo/bst.ts 2>&1 | grep -c 'Error:'); \
	  echo "ts demo: $$n Dafny errors in bst (expected 2)"; test "$$n" -eq 2
	@($(TS_NPX) tla demo/arith.isqrt.tla.ts) 2>&1 | grep 'A loop never ends' >/dev/null && \
	  ($(TS_NPX) tla demo/arith.montgomery.tla.ts) 2>&1 | grep 'Invariant correct is violated' >/dev/null && \
	  ($(TS_NPX) tla demo/arith.barrett.tla.ts) 2>&1 | grep 'No error has been found' >/dev/null && \
	  ($(TS_NPX) tla demo/bst.tla.ts) 2>&1 | grep 'Invariant matchesBitmap is violated' >/dev/null && \
	  ($(TS_NPX) tla demo/pump.tla.ts) 2>&1 | grep 'Invariant unitMatchesMode is violated' >/dev/null && \
	  echo "ts demo: tla-ts finds the hang, Montgomery's, the BST's and the pump's bugs, and misses Barrett's (outside 32-bit bounds)"; \
	  s=$$?; rm -f ts/demo/*_TTrace_*; test $$s -eq 0
	@cd ts && node demo/ports.pbt.ts >/dev/null && \
	  echo "ts demo: fast-check finds the ports' bugs, the interval set's and the pump's, and the NTT moduli miss Montgomery's"

# Blood (blood/). The container sets BLOOD_HOME; elsewhere `make blood-setup`
# installs into it. Every run does all its work: BLOOD_NO_VERDICT_CACHE
# keeps Blood from skipping tests whose result it has cached.
BLOOD_HOME ?= $(HOME)/.local/share/blood/$(shell cat blood/blood-version)
BLOOD_ENV := PATH=$(BLOOD_HOME):$$PATH BLOOD_NO_VERDICT_CACHE=1

blood-setup:
	BLOOD_HOME=$(BLOOD_HOME) scripts/blood-setup.sh

# pkg/verify, at the commit and hash package.lock pins: the lock files
# must not change (`--frozen` refuses a first fetch).
blood-fetch:
	cd blood/fv && $(BLOOD_ENV) blood pkg fetch
	cd blood/demo && $(BLOOD_ENV) blood pkg fetch
	git diff --exit-code -- blood/fv/package.lock blood/demo/package.lock

blood: blood-fetch
	cd blood/fv && $(BLOOD_ENV) blood test
	cd blood/fv && $(BLOOD_ENV) blood test --seeds 0:2000

blood-demo: blood-fetch
	$(BLOOD_ENV) scripts/blood-pbt.py

blood-demo-check: blood-fetch
	$(BLOOD_ENV) scripts/blood-demo-check.sh
