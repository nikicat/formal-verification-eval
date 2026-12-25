#!/usr/bin/env bash
# The Blood demo (blood/demo) still shows what EVALUATION.md reports: of the
# hand-written tests, only the interval set's fails, on its `ensures`; the
# pump's feature tests pass, and both pkg/verify checks of the pump fail;
# within 1000 cases, every property but the plain interval-set one fails.
set -uo pipefail
cd "$(dirname "$0")/../blood/demo"
cp ../fv/props_tests.blood ../fv/pump_tests.blood ../fv/unit_tests.blood .
export BLOOD_NO_VERDICT_CACHE=1

# name=pass or name=fail for each test of a `blood test` run: a run prints
# the tests that fail, and only some of those that pass.
names=$(blood test --list 2>&1 | sed -n 's/^fv\.\(.*\) (depth.*/\1/p')
verdicts() {
	local failed
	failed=$(blood test "$@" 2>&1 | awk '/^fv\./ { sub(/ \(depth.*/, ""); name = substr($0, 4) } /^  fail / { print name }')
	while read -r n; do if grep -qxF "$n" <<<"$failed"; then echo "$n=fail"; else echo "$n=pass"; fi; done <<<"$names"
}

status=0
expect() { # the run's verdicts, then name=verdict pairs
	local got=$1; shift
	for want in "$@"; do
		if grep -qxF "$want" <<<"$got"; then echo "blood demo: $want"; else echo "blood demo: expected $want, got: $(grep -F "${want%=*}=" <<<"$got")"; status=1; fi
	done
}

native=$(verdicts)
expect "$native" "isqrt small=pass" "lower_bound typical=pass" "insert and contains=fail" \
	"pump feature tests=pass" "pump: every reachable state is safe=fail" "pump: the reducer conforms to the spec=fail"
tape=$(verdicts --seeds 0:1000)
expect "$tape" "isqrt plain=fail" "isqrt informed=fail" "lower_bound plain=fail" "lower_bound informed=fail" "IntervalSet informed=fail"
exit $status
