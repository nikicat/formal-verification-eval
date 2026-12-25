#!/usr/bin/env bash
# Installs the Blood release in blood/blood-version into $BLOOD_HOME (the
# Makefile sets it), checked against blood/blood.sha256, from the release
# archive rather than Blood's install.sh. Blood builds native code with
# Clang 16+, which it finds on PATH (Debian: apt install clang lld).
set -euo pipefail
here=$(dirname "$0")/../blood
v=$(cat "$here/blood-version")
: "${BLOOD_HOME:=$HOME/.local/share/blood/$v}"
case $(uname -m) in
	x86_64) arch=x86_64 ;;
	aarch64 | arm64) arch=arm64 ;;
	*) echo "no Blood release for $(uname -m)" >&2; exit 1 ;;
esac
tgz=blood-$v-linux-$arch.tar.gz
if ! "$BLOOD_HOME/blood" --version 2>/dev/null | grep -q "^blood $v "; then
	tmp=$(mktemp -d)
	trap 'rm -rf "$tmp"' EXIT
	curl -fsSLo "$tmp/$tgz" "https://github.com/anomalyco/blood/releases/download/v$v/$tgz"
	(cd "$tmp" && grep " $tgz\$" "$OLDPWD/$here/blood.sha256" | sha256sum -c --quiet -)
	mkdir -p "$BLOOD_HOME"
	tar xzf "$tmp/$tgz" -C "$BLOOD_HOME"
fi
command -v clang >/dev/null || echo "warning: no clang on PATH: Blood can only run tests in its VM" >&2
"$BLOOD_HOME/blood" --version
