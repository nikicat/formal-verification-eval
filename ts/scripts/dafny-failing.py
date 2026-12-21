#!/usr/bin/env python3
"""The Dafny declarations that fail, from `lsc check --backend=dafny` output.

    lsc check --backend=dafny demo/arith.ts | scripts/dafny-failing.py demo/arith.dfy

Prints the names of the declarations (function, method, lemma) that hold an
error or a time-out, sorted, one per line. Counting `Error:` lines instead
depends on the prover: a false goal can fail as one error, several, or a
time-out (Z3 on arm64 times out on the demo's `QinvCorrect`, where amd64
reports its failed assertions).
"""
import re
import sys

dfy = open(sys.argv[1]).read().split("\n")
decl = re.compile(r"^\s*(?:ghost\s+)?(?:function|method|lemma|predicate)\s+(?:\{[^}]*\}\s*)?(\w+)")
name_at = []  # the declaration each line belongs to
current = None
for line in dfy:
    m = decl.match(line)
    if m:
        current = m.group(1)
    name_at.append(current)

failing = set()
for line in sys.stdin:
    m = re.search(r"\.dfy\((\d+),\d+\): Error", line)
    if m:
        failing.add(name_at[int(m.group(1)) - 1])
print("\n".join(sorted(n for n in failing if n)))
