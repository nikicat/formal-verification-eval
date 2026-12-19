#!/bin/sh
# Model-checks src/orders.tla.ts once per configuration (style, isolation
# level) and invariant, and prints one line for each:
#   naive, read committed, stockConserved: violated in N states
# Each run gets its own copy, in target/orders-models/, with the two
# constants rewritten and only one invariant exported (tla-ts stops at the
# first violation, so one run would report one invariant only). Exits 1
# unless the verdicts are what the isolation levels promise: lost updates
# and write skew under read committed, write skew under repeatable read,
# neither under serializable or with the locks.
#
#   ts/scripts/orders-models.sh   (from anywhere)
set -eu
ts=$(cd "$(dirname "$0")/.." && pwd)
out="$ts/../target/orders-models"
mkdir -p "$out"
wrong=0

for config in "naive:read committed" "naive:repeatable read" "naive:serializable" "locking:read committed"; do
  style=${config%%:*}
  iso=${config#*:}
  for inv in stockConserved withinQuota; do
    other=withinQuota
    [ "$inv" = withinQuota ] && other=stockConserved
    f="$out/$style-$(echo "$iso" | tr ' ' -)-$inv.tla.ts"
    sed -e "s/^const ISOLATION = .*/const ISOLATION = \"$iso\" as Isolation;/" \
        -e "s/^const STYLE = .*/const STYLE = \"$style\" as Style;/" \
        -e "s/^export const $other = /const $other = /" \
        "$ts/src/orders.tla.ts" > "$f"
    result=$(cd "$out" && "$ts/node_modules/.bin/tla" "$(basename "$f")" 2>&1 || true)
    if echo "$result" | grep -q "Invariant $inv is violated"; then
      steps=$(echo "$result" | grep -c '^State [0-9]*:')
      verdict="violated, a $steps-state trace"
    elif echo "$result" | grep -q 'No error has been found'; then
      verdict="holds in $(echo "$result" | sed -n 's/.* \([0-9]*\) distinct states found, 0 states left.*/\1/p') states"
    else
      echo "$result" >&2
      verdict="did not run"
    fi
    echo "$style, $iso, $inv: $verdict"
    case "$style/$iso/$inv" in
      "naive/read committed/"*|"naive/repeatable read/withinQuota") want=violated ;;
      *) want=holds ;;
    esac
    case "$verdict" in "$want"*) ;; *) echo "  expected: $want" >&2; wrong=1 ;; esac
  done
done
exit $wrong
