#!/usr/bin/env bash
# Check that Flux still rejects each planted bug in flux/demo, and nothing
# else: the functions with errors, one line per error. The functions of
# flux/demo/src/gaps.rs are wrong too, but Flux accepts them; if one shows up
# here, a limit stated in REPORT.md is gone.
set -euo pipefail
cd "$(dirname "$0")/../flux/demo"

want="barrett::Barrett::new
code::isqrt
code::isqrt
code::lower_bound
contract::isqrt_131072_wrong
lower_bound::lower_bound
lower_bound::lower_bound
pr1::lower_bound"

touch src/lib.rs
out=$(PATH="$FLUX_HOME/sysroot/bin:$PATH" FLUXFLAGS=-Ffixpoint-timeout=60 cargo flux 2>&1 || true)
got=$(printf '%s\n' "$out" | sed -n "s/.*--only-check='def:\(.*\)'.*/\1/p" | LC_ALL=C sort)

echo "flux demo: errors in:"
printf '  %s\n' $got
if [ "$got" != "$want" ]; then
	printf '%s\n' "$out" | tail -40 >&2
	echo "flux demo: expected errors in:" >&2
	printf '  %s\n' $want >&2
	exit 1
fi
