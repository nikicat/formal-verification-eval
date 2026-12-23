#!/usr/bin/env bash
# Check that Gobra still rejects each planted bug in go/demo, and nothing
# else. The arguments are the command that runs Gobra on it.
#
# Each bug has its error, at its line, but the three-step Montgomery can be
# rejected in three ways: Z3 mostly runs into the time limit on it, but can
# also find the false precondition, or give up ("inconclusive"). Which one
# varies from run to run, so all count, and the output says which it was. No
# answer at all does not count, nor does a solver that crashed.
#
# Two attempts: a goal that should fail at once sometimes takes longer than
# the limit instead (see scripts/boogie-time-limit.sh).
set -euo pipefail

want="arith.go:32 Postcondition might not hold.
demo.go:101 Fold might fail.
demo.go:31 Expression may cause integer overflow.
demo.go:32 Expression may cause integer overflow.
demo.go:55 Loop invariant might not be established.
demo.go:57 Loop invariant might not be established.
three-step Montgomery"

for try in 1 2; do
	out=$("$@" 2>&1 || true)
	# Gobra prints an answer that is not an error twice, hence sort -u.
	got=$(printf '%s\n' "$out" | sed -nE \
		-e "s/ \(<no position>\)$//; s/.*(Verification .*(timed out|inconclusive|out of|exception).*)/\1/p" \
		-e 's/.*ERROR viper\.gobra\.Gobra - \t<\/work\/demo\/([^:]*:[0-9]+):[0-9]+> (.*[^ ]) *$/\1 \2/p' |
		LC_ALL=C sort -u)
	echo "gobra demo, attempt $try: rejected:"
	printf '%s\n' "$got" | sed 's/^/  /'
	got=$(printf '%s\n' "$got" | sed -E \
		-e "/NewMontgomery_[0-9a-f]*_F/s/.*(timed out|inconclusive).*/three-step Montgomery/" \
		-e 's/^arith\.go:101 Precondition of call arith\.LemmaNegate.*/three-step Montgomery/' |
		LC_ALL=C sort)
	[ "$got" = "$want" ] && exit 0
	printf '%s\n' "$out" >&2
done
echo "gobra demo: expected:" >&2
printf '%s\n' "$want" | sed 's/^/  /' >&2
exit 1
