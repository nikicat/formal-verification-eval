#!/bin/sh
# Boogie, as Gobra's Carbon backend runs it, with a time limit per goal and
# retries. Carbon sets no limit, and Z3 cannot refute some nonlinear goals:
# without one, a false goal such as go/demo's three-step Montgomery makes
# Gobra run forever. With one, Gobra reports a timeout, as an internal error
# that names the function but no line.
#
# Z3's time on a correct goal is heavy-tailed: go/sorted usually verifies in
# 5 s, but in about one run in five one goal took 4 minutes or more
# (EVALUATION.md). So a run in which a goal times out is repeated with
# another Z3 seed, up to BOOGIE_TRIES times; only the last run's output
# reaches Carbon, which takes any other line, on stdout or stderr, for an
# error, so a retry is silent. `make gobra` and `make gobra-demo-check`
# mount this into the container and set BOOGIE_TIME_LIMIT (seconds) and
# BOOGIE_TRIES.
#
# Z3 also crashes, now and then: on GitHub's runners it segfaults on go/demo's
# Montgomery goal in about one run in eleven, and Boogie then reports the goal
# as "inconclusive" after a broken pipe (or, if Z3 dies before its first
# goal, Boogie itself dies of an unhandled exception), which is neither a
# proof, a counterexample nor a timeout. A run with a crash is repeated, up to
# BOOGIE_CRASH_TRIES times, whatever BOOGIE_TRIES says.
limit=${BOOGIE_TIME_LIMIT:-120}
tries=${BOOGIE_TRIES:-3}
crash_tries=${BOOGIE_CRASH_TRIES:-3}
crashes=0
prog=$(mktemp)
out=$(mktemp)
trap 'rm -f "$prog" "$out"' EXIT
cat > "$prog"  # Carbon sends the program on stdin
seed=0
while :; do
  /boogie/Boogie /timeLimit:"$limit" /proverOpt:O:smt.random_seed="$seed" "$@" < "$prog" > "$out" 2>&1
  status=$?
  if grep -q -e 'SKIPPED because of internal error' -e '^Unhandled exception' "$out"; then
    crashes=$((crashes + 1))
    if [ "$crashes" -lt "$crash_tries" ]; then continue; fi
    break
  fi
  seed=$((seed + 1))
  if [ "$seed" -ge "$tries" ] || ! grep -q 'timed out' "$out"; then break; fi
done
cat "$out"
exit $status
