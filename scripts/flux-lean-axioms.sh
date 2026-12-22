#!/usr/bin/env bash
# Flux checks that the Lean proofs of flux/lean do not use `sorry`, and
# nothing more: with `axiom cheat : False` it accepts any proof. This allows
# only Lean's three standard axioms, and expects one proof per function
# marked #[proven_externally]. Run after Flux, which writes the files that
# print the axioms.
set -euo pipefail
cd "$(dirname "$0")/../flux/lean"

want=$(cat src/*.rs | grep -c '^ *#\[proven_externally\]')
out=$(cd lean_proofs && lake build LeanProofs.Basic)
# A long list of axioms may span lines.
used=$(printf '%s\n' "$out" | tr '\n' ' ' |
	grep -oE "'F\.[A-Za-z0-9_]+' (depends on axioms: \[[^]]*\]|does not depend on any axioms)")
got=$(printf '%s\n' "$used" | wc -l)
if [ "$got" -ne "$want" ]; then
	echo "flux-lean: axioms printed for $got proofs, expected $want" >&2
	exit 1
fi
if printf '%s\n' "$used" | grep -oP '\[\K[^]]*' | tr -d ' ' | tr ',' '\n' |
	grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
	echo "flux-lean: a proof rests on the axioms above" >&2
	exit 1
fi
echo "flux-lean: $got Lean proofs, standard axioms only"
