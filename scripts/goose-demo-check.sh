#!/usr/bin/env bash
# Check that the Perennial proof attempts of go/demo's planted bugs fail as
# expected: exactly N errors (the argument), each on a line marked ✗ in
# perennial/FvEval/Demo/, and no error anywhere else.
set -euo pipefail
want_n=$1
cd "$(dirname "$0")/../perennial"

got=$(lake build FvEval.Demo 2>&1 |
  grep -o '^error: FvEval/Demo/[A-Za-z0-9]*\.lean:[0-9]*' | sed 's/^error: //' | sort || true)
want=$(grep -n '✗' FvEval/Demo/*.lean | cut -d: -f1,2 | sort)

n=$(printf '%s\n' "$got" | grep -c . || true)
echo "goose demo: $n errors (expected $want_n), at:"
printf '  %s\n' $got
if [ "$n" -ne "$want_n" ] || [ "$got" != "$want" ]; then
  echo "goose demo: expected the errors at the lines marked ✗:" >&2
  printf '  %s\n' $want >&2
  exit 1
fi
