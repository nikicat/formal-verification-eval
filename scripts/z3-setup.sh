#!/usr/bin/env bash
# Installs the Z3 that go/z3-version names into $Z3_HOME (the Makefile sets
# it), checked against go/z3.sha256. Gobra's image ships Z3 4.16.0, whose
# nonlinear solver can segfault (EVALUATION.md, "Z3 crashes"); `make gobra`
# mounts this one over it. The binary comes from the release's Python wheel:
# its x86_64 build needs glibc 2.27, where the release's own Linux archive
# needs 2.43, newer than the Gobra image's 2.39.
set -euo pipefail
here=$(dirname "$0")/../go
v=$(cat "$here/z3-version")
: "${Z3_HOME:=$HOME/.local/share/z3/$v}"
case $(uname -m) in
	x86_64) whl=z3_solver-$v.0-py3-none-manylinux_2_27_x86_64.whl ;;
	aarch64 | arm64) whl=z3_solver-$v.0-py3-none-manylinux_2_38_aarch64.whl ;;
	*) echo "no Z3 wheel for $(uname -m)" >&2; exit 1 ;;
esac
if ! "$Z3_HOME/z3" --version 2>/dev/null | grep -q "^Z3 version $v "; then
	tmp=$(mktemp -d)
	trap 'rm -rf "$tmp"' EXIT
	curl -fsSLo "$tmp/$whl" "https://github.com/Z3Prover/z3/releases/download/z3-$v/$whl"
	(cd "$tmp" && grep " $whl\$" "$OLDPWD/$here/z3.sha256" | sha256sum -c --quiet -)
	mkdir -p "$Z3_HOME"
	unzip -q -o -j "$tmp/$whl" "z3_solver-$v.0.data/data/bin/z3" -d "$Z3_HOME"
	chmod 755 "$Z3_HOME/z3"
fi
"$Z3_HOME/z3" --version
