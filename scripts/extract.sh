#!/usr/bin/env bash
# Rust -> LLBC (Charon) -> Lean (Aeneas).
#
# Usage: scripts/extract.sh [CRATE_DIR]   (default: the repo root crate)
#
# Writes lean/<CrateName>/{Types,Funs}.lean, where <CrateName> is the crate
# name in UpperCamelCase (playground -> Playground). The generated files are
# checked in, so a diff of them after a Rust change shows exactly what the
# proofs now have to deal with.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
crate=$(cd "${1:-$root}" && pwd)
CHARON=${CHARON:-$HOME/src/charon/bin/charon}
AENEAS=${AENEAS:-$HOME/src/aeneas/bin/aeneas}

name=$(sed -n 's/^name *= *"\(.*\)"/\1/p' "$crate/Cargo.toml" | head -1)
module=$(echo "$name" | sed -E 's/(^|_)([a-z])/\U\2/g')
llbc="$root/target/llbc/$name.llbc"
mkdir -p "$root/target/llbc"

# 1. Charon runs rustc on the crate and dumps its MIR, cleaned up into LLBC
#    (structured control flow, explicit borrows), as JSON. A crate can list
#    extra Charon arguments, one per line, in charon.args (idioms/ uses it to
#    extract only the items Aeneas can translate).
args=()
[ -f "$crate/charon.args" ] && mapfile -t args < "$crate/charon.args"
(cd "$crate" && "$CHARON" cargo --preset=aeneas "${args[@]}" --dest-file "$llbc")

# 2. Aeneas borrow-checks the LLBC symbolically and translates each function
#    into a pure Lean function in the `Result` monad: overflow, out-of-bounds
#    indexing and panics become `fail`, and loops become `loop` over a body.
"$AENEAS" -backend lean -split-files -dest "$root/lean/$module" "$llbc"
