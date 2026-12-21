#!/bin/sh
# Runs pdd-kit's LemmaScript report and trust gate on ts/pdd (task Tn442a),
# with pdd-kit's own pins: lsc 0.6.19, Lean 4.34 and their Lake packages.
#
#     ts/scripts/pdd-kit.sh [WORK]
#
# WORK (default: ts/.lake/pdd-kit) gets a checkout of pdd-kit at PDD_KIT
# with its native module built, its pinned tools (~4.6 GB, PDD_KIT_TOOLS_HOME),
# and a Lake package of the unit. Nothing is installed into an agent or
# into ~/.pdd-kit. Needs git, node, npm and cargo; the first run downloads
# and builds for a few minutes.
set -eu
PDD_KIT=6f0c5da20ac9eaeaa48e01df71223b0bf02fa032
ts="$(cd "$(dirname "$0")/.." && pwd)"
work="${1:-$ts/.lake/pdd-kit}"
mkdir -p "$work"
work="$(cd "$work" && pwd)"
export PDD_KIT_TOOLS_HOME="$work/tools"

if [ ! -d "$work/pdd-kit/.git" ]; then
  git init -q "$work/pdd-kit"
  git -C "$work/pdd-kit" fetch -q --depth 1 https://github.com/githubnext/pdd-kit "$PDD_KIT"
  git -C "$work/pdd-kit" checkout -q FETCH_HEAD
fi
test "$(git -C "$work/pdd-kit" rev-parse HEAD)" = "$PDD_KIT"
pdd() { node "$work/pdd-kit/bin/pdd-kit.mjs" "$@"; }
if ! pdd --version >/dev/null 2>&1; then
  (cd "$work/pdd-kit" && npm ci --ignore-scripts --no-audit --no-fund && npm run build:native)
fi

# The unit: a Lake package as pdd-kit lays one out, in a git repository of its own.
unit="$work/unit"
mkdir -p "$unit/src"
cp "$ts/pdd/src/intervalSet.ts" "$ts/pdd/src/intervalSet.proof.lean" "$ts/src/intervalSet.spec.lean" "$unit/src/"
[ -d "$unit/.git" ] || git init -q "$unit"
printf '{"name":"pdd-unit","private":true,"type":"module"}\n' > "$unit/package.json"
echo 'leanprover/lean4:v4.34.0' > "$unit/lean-toolchain"
cat > "$unit/lakefile.lean" <<'LAKE'
import Lake
open Lake DSL

require LemmaScript from ".pdd-kit/vendor/LemmaScript"

package «pdd-unit» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib IntervalSet where
  srcDir := "src"
  roots := #[`«intervalSet.types», `«intervalSet.spec», `«intervalSet.def», `«intervalSet.proof»]
LAKE

cd "$unit"
pdd tool lemmascript install
"$PDD_KIT_TOOLS_HOME"/lemmascript/0.6.19/node_modules/.bin/lsc gen --backend=lean src/intervalSet.ts >/dev/null
pdd tool lemmascript report src/intervalSet.ts > report.txt
if grep -E '^(ACCESSOR|UNFAITHFUL|UNSOUND)' report.txt; then
  echo "pdd-kit: the report refuses ts/pdd/src/intervalSet.ts" >&2
  exit 1
fi
pdd tool lemmascript trust src/intervalSet.ts | tail -1
