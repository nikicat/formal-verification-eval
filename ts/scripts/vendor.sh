#!/usr/bin/env bash
# Fetches LemmaScript's Lean library and Velvet 2, at pinned commits, into
# ts/.vendor/ (gitignored). LemmaScript's lakefile requires Velvet from
# "../velvet", so the two are siblings. Mathlib comes from its cache.
set -euo pipefail
cd "$(dirname "$0")/.."
LEMMASCRIPT_REV=v0.6.23   # matches the lemmascript version in package.json
VELVET_REV=449872393731a9877eafbcfaa92bf5d4dd9f3371   # branch lemma2

fetch() { # url dir rev
  if [ ! -d "$2/.git" ]; then git clone -q "$1" "$2"; fi
  if [ "$(git -C "$2" rev-parse HEAD)" != "$(git -C "$2" rev-parse "$3^{commit}" 2>/dev/null)" ]; then
    git -C "$2" fetch -q origin
    git -C "$2" checkout -q --detach "$3"
  fi
}
mkdir -p .vendor
fetch https://github.com/midspiral/LemmaScript.git .vendor/LemmaScript "$LEMMASCRIPT_REV"
fetch https://github.com/namin/velvet.git .vendor/velvet "$VELVET_REV"
