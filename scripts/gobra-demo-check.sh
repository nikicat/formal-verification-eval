#!/usr/bin/env bash
# Check that Gobra's output on go/demo (on stdin) shows each planted bug
# once, and nothing else:
# - demo.go: exactly N errors (the argument), one at its line for each
#   error the bugs cause;
# - NewBarrett and NewMontgomery of demo/arith.go: one finding each, either
#   an error inside the function (its spec included) or a timeout of the
#   function. Both goals are false and nonlinear, and Z3 5.5.0 refutes one,
#   gives up on it ("incomplete quantifiers", an error to Boogie) or runs
#   past the limit, by run and by machine (EVALUATION.md).
# Any other error or timeout fails the check. The findings are printed
# either way, so a failure on CI shows what was found.
set -euo pipefail
want_demo=$1
arith=$(dirname "$0")/../go/demo/arith.go

out=$(cat)

# file:line of each error; Gobra runs with go/ mounted at /work.
errors=$(printf '%s\n' "$out" |
  grep -o -P 'ERROR viper\.gobra\.Gobra - \t</work/\K[^:>]+:[0-9]+' || true)
# The function of each timeout, once per function (Gobra repeats the line in
# its "internal error" message, which does not start with stdin.bpl).
timeouts=$(printf '%s\n' "$out" |
  grep -o -P "^stdin\.bpl.*Verification of '\K[A-Za-z0-9]+(?=_[0-9a-f]+_F' timed out)" |
  sort -u || true)

# The top-level declaration each line of arith.go belongs to: the first one
# whose closing brace is at or after the line, so that a function's spec
# comments, above it, count as the function's.
owner() {
  awk -v l="$1" '/^(func|type) /{n=$2; sub(/[(\[].*/, "", n)}
    /^}/ && NR >= l {print n; exit}' "$arith"
}

n_demo=0; n_barrett=0; n_montgomery=0; other=()
for e in $errors; do
  case $e in
    demo/demo.go:*) n_demo=$((n_demo + 1)) ;;
    demo/arith.go:*)
      case $(owner "${e##*:}") in
        NewBarrett) n_barrett=$((n_barrett + 1)) ;;
        NewMontgomery) n_montgomery=$((n_montgomery + 1)) ;;
        *) other+=("error at $e") ;;
      esac ;;
    *) other+=("error at $e") ;;
  esac
done
for t in $timeouts; do
  case $t in
    NewBarrett) n_barrett=$((n_barrett + 1)) ;;
    NewMontgomery) n_montgomery=$((n_montgomery + 1)) ;;
    *) other+=("timeout of $t") ;;
  esac
done

echo "gobra demo: demo.go $n_demo errors (expected $want_demo); NewBarrett $n_barrett and NewMontgomery $n_montgomery findings (expected 1 each); ${#other[@]} others"
for e in $errors; do echo "  error at $e"; done
for t in $timeouts; do echo "  timeout of $t"; done
for o in "${other[@]}"; do echo "  unexpected: $o"; done
[ "$n_demo" -eq "$want_demo" ] && [ "$n_barrett" -eq 1 ] &&
  [ "$n_montgomery" -eq 1 ] && [ "${#other[@]}" -eq 0 ]
