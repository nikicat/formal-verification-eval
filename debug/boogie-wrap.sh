#!/bin/sh
# Throwaway: point Boogie at the Z3 wrapper.
for a; do shift; case $a in /proverOpt:PROVER_PATH=*) set -- "$@" /proverOpt:PROVER_PATH=/z3wrap.sh;; *) set -- "$@" "$a";; esac; done
exec /boogie-time-limit.sh "$@"
