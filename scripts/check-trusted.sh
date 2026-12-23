#!/usr/bin/env bash
# Fails if the verified code uses an escape hatch: something that tells the
# verifier to accept a fact or a function without checking it. Every tool
# has some, and each one is a place where a proof can be "green" without
# proving anything. The demo code (demo/, verus/demo.rs, flux/demo/, go/demo/,
# lean/PlaygroundBuggy/, ts/demo/, perennial/FvEval/Demo/) is not checked: it is expected to fail anyway.
#
# Lean is also checked semantically by `make verify` (#print axioms); this
# is the cheap textual check for all three, run before any tool is set up.
set -uo pipefail
cd "$(dirname "$0")/.."

status=0
check() { # tool, regex, files...
	local tool=$1 re=$2
	shift 2
	if grep -n -H -P "$re" "$@"; then
		echo "check-trusted: $tool escape hatch above; the proof would not be checked" >&2
		status=1
	fi
}

# Verus: bodies or facts taken on trust.
check Verus '\bexternal_body\b|\bexternal_fn_specification\b|\bassume_specification\b|verifier::external\b|\bassume\s*\(|\badmit\s*\(|exec_allows_no_decreases' \
	verus/lib.rs verus/concurrent.rs verus/spec_checks.rs verus/spsc.rs verus/bst_loop.rs src/interval_set.rs src/interval_set/proofs.rs src/interval_set/order.rs src/barrett.rs src/montgomery.rs src/montgomery/proofs.rs src/bst.rs idioms/src/as_written.rs idioms/src/rewritten.rs

# The same for verus/reservations.rs, but for the retry loop of `adjust`,
# which opts out of the termination check: under contention another
# handler can win every compare-and-set, so termination cannot be proved;
# what holds whenever it returns is.
check Verus '\bexternal_body\b|\bexternal_fn_specification\b|\bassume_specification\b|verifier::external\b|\bassume\s*\(|\badmit\s*\(' \
	verus/reservations.rs

# Flux: bodies, facts or whole items taken on trust. All of them are in
# flux/src/trusted.rs: one axiom, one property and one trusted impl. Strict
# overflow checking must stay on: it is off by default, and then Flux
# accepts an isqrt that overflows.
FLUX_HATCH='\btrusted(_impl|_derive)?\b(?!::|;)|\bignore\b|\baxiom\b|\bproperty\b|\bproven_externally\b|\bextern_spec\b|\bassume_parametric\b|\bno_panic\b|\bshould_fail\b|\bcheck_overflow\b|\ballow_'
check Flux "^(?!\s*//).*($FLUX_HATCH)" $(ls flux/src/*.rs | grep -v '/trusted\.rs$')
n=$(grep -c -P "^(?!\s*//).*($FLUX_HATCH)" flux/src/trusted.rs)
if [ "$n" -ne 3 ]; then
	echo "check-trusted: flux/src/trusted.rs has $n assumptions, not the 3 it documents" >&2
	status=1
fi

# flux/lean: one trusted impl, the vector. What its specs mean by the
# elements of a vector is three Lean definitions, in lean_proofs/LeanProofs/
# User/Struct and Fun. `proven_externally` is no hatch there: `make flux-lean`
# checks the Lean proofs, and their axioms. `should_fail` is for the planted
# bugs of demo.rs only.
LEAN_HATCH='\btrusted(_impl|_derive)?\b(?!::|;)|\bignore\b|\baxiom\b|\bproperty\b|\bextern_spec\b|\bassume_parametric\b|\bno_panic\b|\bcheck_overflow\b|\ballow_'
check Flux "^(?!\s*//).*($LEAN_HATCH)" $(ls flux/lean/src/*.rs | grep -v '/vector\.rs$')
check Flux '^(?!\s*//).*\bshould_fail\b' $(ls flux/lean/src/*.rs | grep -v '/demo\.rs$')
n=$(grep -c -P "^(?!\s*//).*($LEAN_HATCH)" flux/lean/src/vector.rs)
if [ "$n" -ne 1 ]; then
	echo "check-trusted: flux/lean/src/vector.rs has $n assumptions, not the one it documents" >&2
	status=1
fi
n=$(ls flux/lean/lean_proofs/LeanProofs/User/Struct/*.lean flux/lean/lean_proofs/LeanProofs/User/Fun/*.lean | wc -l)
if [ "$n" -ne 3 ]; then
	echo "check-trusted: flux/lean gives $n Lean definitions to Flux's specs, not the 3 it documents" >&2
	status=1
fi
check Lean '\bsorry\b|\badmit\b|^\s*axiom\b|\bnative_decide\b|\bimplemented_by\b|@\[extern' \
	$(find flux/lean/lean_proofs/LeanProofs/User -name '*.lean')
if ! grep -q '^lean = "check"$' flux/lean/Cargo.toml; then
	echo "check-trusted: flux/lean/Cargo.toml does not check the Lean proofs" >&2
	status=1
fi
check Flux '^\s*(trusted|ignore|trusted-impl|lean-|allow-|include)|metadata\.flux\.' flux/lean/Cargo.toml

for f in flux/Cargo.toml flux/demo/Cargo.toml flux/lean/Cargo.toml; do
	if ! grep -q '^check-overflow = "strict"$' "$f"; then
		echo "check-trusted: $f does not turn overflow checking on" >&2
		status=1
	fi
done
check Flux '^\s*(trusted|ignore|trusted-impl|lean|allow-)|metadata\.flux\.' flux/Cargo.toml

# Gobra: `trusted` skips a function body; `assume` and `inhale` add facts.
check Gobra '\btrusted\b|@\s*assume\b|^\s*assume\b|\binhale\b' \
	$(ls go/sorted/*.go go/arith/*.go | grep -v '_test\.go$')

# Lean: unproved goals, new axioms, or code swapped in at run time.
check Lean '\bsorry\b|\badmit\b|^\s*axiom\b|\bnative_decide\b|\bimplemented_by\b|@\[extern' \
	lean/Playground/Spec.lean lean/Playground/SpecChecks.lean lean/Playground/IntervalSet.lean lean/Playground/Barrett.lean lean/Playground/Montgomery.lean lean/Playground/Bst.lean lean/Idioms/Spec.lean model/Model/IntervalSet.lean model/Main.lean

# Goose and Perennial: the proofs, and goose's and proofgen's output for our
# packages (Perennial's own library is its trusted base, not checked here).
check Lean '\bsorry\b|\badmit\b|^\s*axiom\b|\bnative_decide\b|\bimplemented_by\b|@\[extern' \
	perennial/FvEval/Proof/*.lean perennial/CheckAxioms.lean \
	$(find perennial/FvEval/Code perennial/FvEval/GeneratedProof -name '*.lean')

# LemmaScript (TypeScript): `//@ assume` and `//@ havoc` add facts, `//@ extern`
# and `//@ skip` take a function on trust; and the hand-written Lean, as above.
check LemmaScript '//@\s*(assume|havoc|autohavoc|extern|skip)\b' ts/src/intervalSet.ts ts/src/stock.ts
check Lean '\bsorry\b|\badmit\b|^\s*axiom\b|\bnative_decide\b|\bimplemented_by\b|@\[extern' \
	ts/src/intervalSet.spec.lean ts/src/intervalSet.proof.lean

# Dafny (the LemmaScript Dafny backend's proof file): assumed facts, axioms,
# bodies skipped or swapped.
check Dafny '\bassume\b|\{:axiom\}|\{:verify\s+false\}|\{:extern\b|\{:only\b' $(ls ts/src/*.dfy | grep -v '\.contract\.dfy$')

# A contract test (ts/src/*.contract.dfy) calls a function of arith.ts, which
# lsc writes there as a bodiless `function {:axiom}` with its contract only:
# that is the test. Allowed only if ts/src/arith.dfy proves a function of
# that name; any other escape hatch in the file is refused as above.
for f in ts/src/*.contract.dfy; do
	check Dafny '\bassume\b|\{:verify\s+false\}|\{:extern\b|\{:only\b' "$f"
	grep -n -H -P '\{:axiom\}' "$f" | while IFS= read -r line; do
		name=$(printf '%s\n' "$line" | grep -oP '^[^:]+:\d+:function \{:axiom\} \K\w+(?=\()')
		if [ -z "$name" ] || ! grep -q -P "^(function|method) $name\(" ts/src/arith.dfy; then
			printf '%s\n' "$line"
			echo "check-trusted: Dafny axiom above is not a proved function of arith.ts" >&2
			exit 1
		fi
	done || status=1
done

[ $status -eq 0 ] && echo "check-trusted: no escape hatches in the verified code"
exit $status
