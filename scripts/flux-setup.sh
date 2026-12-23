#!/usr/bin/env bash
# Builds Flux at the commit in flux/flux-version, with its Rust toolchain,
# into $FLUX_HOME (the Makefile sets it). From source, because Flux deletes
# its dated releases after 30 days. About 4 minutes on 8 cores.
#
# Not pinned: liquid-fixpoint, whose rolling release Flux's installer
# downloads (the version is printed). Z3 is, by the installer: 4.15.3.
# Flux's installer also links cargo-flux and flux into cargo's bin directory.
set -euo pipefail
rev=$(cat "$(dirname "$0")/../flux/flux-version")
: "${FLUX_HOME:=$HOME/.local/share/flux/$rev}"
export FLUX_HOME
fixpoint=$FLUX_HOME/sysroot/bin/fixpoint

if ! grep -qs "^sha_full = \"$rev\"" "$FLUX_HOME/sysroot/sysroot.toml"; then
	src=$(mktemp -d)
	trap 'rm -rf "$src"' EXIT
	git -C "$src" init -q
	git -C "$src" fetch -q --depth 1 https://github.com/flux-rs/flux "$rev"
	git -C "$src" checkout -q FETCH_HEAD
	cd "$src"
	channel=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
	rustup toolchain install "$channel" --profile minimal --no-self-update --component rust-src,rustc-dev,llvm-tools
	RUSTUP_TOOLCHAIN=$channel cargo xtask install --bundle-solvers
fi
# A cached build still needs the toolchain: Flux loads its rustc as a library.
rustup toolchain install "$(sed -n 's/^toolchain = "\(.*\)"/\1/p' "$FLUX_HOME/sysroot/sysroot.toml")" --profile minimal --no-self-update
echo "Flux $rev in $FLUX_HOME, with $("$fixpoint" --version | grep '^fixpoint')"
