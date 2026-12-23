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
limit=${BOOGIE_TIME_LIMIT:-120}
tries=${BOOGIE_TRIES:-3}
prog=$(mktemp)
out=$(mktemp)
trap 'rm -f "$prog" "$out"' EXIT
cat > "$prog"  # Carbon sends the program on stdin
seed=0
while :; do
  /boogie/Boogie /timeLimit:"$limit" /proverOpt:O:smt.random_seed="$seed" "$@" < "$prog" > "$out"
  status=$?
  seed=$((seed + 1))
  if [ "$seed" -ge "$tries" ] || ! grep -q 'timed out' "$out"; then break; fi
done
cat "$out"
# Without this, Gobra takes a Boogie that crashed for one that found no
# (further) errors.
grep -q '^Boogie program verifier finished with' "$out" ||
  echo "Boogie stopped before it was finished (exit status $status)"
exit $status
