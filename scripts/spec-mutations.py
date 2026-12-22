#!/usr/bin/env python3
"""Spec drift, measured (task Tj5gt7).

Weakens each tool's spec by one mechanical edit, the way a spec drifts in
practice: a conjunct dropped, a precondition added, a precondition that
nothing can meet, a shared definition loosened. Then it runs that tool's
automatic checks (its proof, spec checks and demo check, or its tests) and
reports which of them notice. A weakening that no check notices is spec
drift that only a reviewer can catch.

    scripts/spec-mutations.py [tool ...]   # e.g. lean verus; default: all

Slow (Gobra takes minutes per run). Each edit is undone from the file's
saved contents before the next one; the files must be committed and clean.
Writes the table to target/spec-mutations.md as well as stdout.
"""
import os
import pathlib
import signal
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent

ISQRT = "isqrt"
LB = "lower_bound"
VALID = "valid"  # the interval set's invariant: TypeScript has no lower_bound

# The edits. Each is (function, kind, file, old text, new text); the old
# text must occur exactly once.
MUTATIONS = {
    "lean": [
        (ISQRT, "drop a conjunct", "lean/Playground/Spec.lean",
         "theorem isqrt.spec (n : U32) :\n    isqrt n ⦃ r => r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) ⦄",
         "theorem isqrt.spec (n : U32) :\n    isqrt n ⦃ r => r.val * r.val ≤ n.val ⦄"),
        (ISQRT, "add a precondition", "lean/Playground/Spec.lean",
         "theorem isqrt.spec (n : U32) :", "theorem isqrt.spec (n : U32) (_h : n.val < 65536) :"),
        (ISQRT, "unsatisfiable precondition", "lean/Playground/Spec.lean",
         "theorem isqrt.spec (n : U32) :", "theorem isqrt.spec (n : U32) (_h : n.val < 0) :"),
        (LB, "loosen a shared definition", "lean/Playground/Spec.lean",
         "  r ≤ l.length ∧\n  (∀ i, i < r → l[i]!.val < x.val) ∧\n", "  r ≤ l.length ∧\n"),
    ],
    "verus": [
        (ISQRT, "drop a conjunct", "verus/lib.rs",
         "    ensures\n        r * r <= n,\n        n < (r + 1) * (r + 1),\n{",
         "    ensures\n        r * r <= n,\n{"),
        (ISQRT, "add a precondition", "verus/lib.rs",
         "pub fn isqrt(n: u32) -> (r: u32)\n    ensures",
         "pub fn isqrt(n: u32) -> (r: u32)\n    requires\n        n < 65536,\n    ensures"),
        (ISQRT, "unsatisfiable precondition", "verus/lib.rs",
         "pub fn isqrt(n: u32) -> (r: u32)\n    ensures",
         "pub fn isqrt(n: u32) -> (r: u32)\n    requires\n        n < 0,\n    ensures"),
        (LB, "loosen a shared definition", "verus/lib.rs",
         "    &&& 0 <= r <= s.len()\n    &&& forall|i: int| 0 <= i < r ==> s[i] < x\n",
         "    &&& 0 <= r <= s.len()\n"),
    ],
    "flux": [
        (ISQRT, "drop a conjunct", "flux/src/specs.rs",
         "u32{r: r * r <= n && n < (r + 1) * (r + 1)};", "u32{r: r * r <= n};"),
        (ISQRT, "add a precondition", "flux/src/specs.rs",
         "(r + 1) * (r + 1)};", "(r + 1) * (r + 1)} requires n < 65536;"),
        (ISQRT, "unsatisfiable precondition", "flux/src/specs.rs",
         "(r + 1) * (r + 1)};", "(r + 1) * (r + 1)} requires n < 0;"),
        (LB, "drop a conjunct", "flux/src/lower_bound.rs",
         "r <= s.len && (k < r => at(s.elems, k) < x)\n", "r <= s.len\n"),
    ],
    "flux-lean": [
        (LB, "loosen a shared definition", "flux/lean/src/defs.rs",
         "        && forall i { 0 <= i && i < r => get(a, i) < x }\n", ""),
        (LB, "unsatisfiable precondition", "flux/lean/src/sorted.rs",
         "x, r)} requires sorted(v.elems, v.len))]", "x, r)} requires sorted(v.elems, v.len) && v.len < 0)]"),
        ("insert_sorted", "loosen a shared definition", "flux/lean/src/defs.rs",
         "\n        && forall i { p <= i && i < n => get(new, i + 1) == get(old, i) }", ""),
        (VALID, "loosen a shared definition", "flux/lean/src/defs.rs",
         "\n        && forall i { 0 <= i && i < n - 1 => hi(s, i) < lo(s, i + 1) }", ""),
    ],
    "gobra": [
        (ISQRT, "drop a conjunct", "go/sorted/sorted.go",
         "// @ ensures integer(r) * integer(r) <= integer(n)\n// @ ensures integer(n) < (integer(r) + 1) * (integer(r) + 1)\n",
         "// @ ensures integer(r) * integer(r) <= integer(n)\n"),
        (ISQRT, "add a precondition", "go/sorted/sorted.go",
         "// @ requires 0 <= n\n// @ ensures integer(r) * integer(r)",
         "// @ requires 0 <= n\n// @ requires n < 65536\n// @ ensures integer(r) * integer(r)"),
        (ISQRT, "unsatisfiable precondition", "go/sorted/sorted.go",
         "// @ requires 0 <= n\n// @ ensures integer(r) * integer(r)",
         "// @ requires 0 <= n\n// @ requires n < 0\n// @ ensures integer(r) * integer(r)"),
        (LB, "drop a conjunct", "go/sorted/sorted.go",
         "// @ ensures 0 <= r && r <= len(a)\n// @ ensures forall i int :: { a[i] } 0 <= i && i < r ==> a[i] < x\n",
         "// @ ensures 0 <= r && r <= len(a)\n"),
    ],
    "perennial": [
        (ISQRT, "drop a conjunct", "perennial/FvEval/Proof/Sorted.lean",
         "⌜uint.nat r * uint.nat r ≤ uint.nat n ∧ uint.nat n < (uint.nat r + 1) * (uint.nat r + 1)⌝ }} := by",
         "⌜uint.nat r * uint.nat r ≤ uint.nat n⌝ }} := by"),
        (ISQRT, "add a precondition", "perennial/FvEval/Proof/Sorted.lean",
         "theorem wp_Isqrt (n : w32) :", "theorem wp_Isqrt (n : w32) (_h : uint.nat n < 65536) :"),
        (ISQRT, "unsatisfiable precondition", "perennial/FvEval/Proof/Sorted.lean",
         "theorem wp_Isqrt (n : w32) :", "theorem wp_Isqrt (n : w32) (_h : uint.nat n < 0) :"),
        (LB, "loosen a shared definition", "perennial/FvEval/Proof/Sorted.lean",
         "  r ≤ vs.length ∧\n  (∀ (i : Nat) (v : w32), i < r → vs[i]? = some v → uint.nat v < uint.nat x) ∧\n",
         "  r ≤ vs.length ∧\n"),
    ],
    "lemmascript": [
        (ISQRT, "drop a conjunct", "ts/src/arith.ts",
         "  //@ ensures \\result * \\result <= n && n < (\\result + 1) * (\\result + 1)\n",
         "  //@ ensures \\result * \\result <= n\n"),
        (ISQRT, "add a precondition", "ts/src/arith.ts",
         "  //@ type n nat\n  //@ ensures", "  //@ type n nat\n  //@ requires n < 65536\n  //@ ensures"),
        (ISQRT, "unsatisfiable precondition", "ts/src/arith.ts",
         "  //@ type n nat\n  //@ ensures", "  //@ type n nat\n  //@ requires n < 0\n  //@ ensures"),
        (VALID, "loosen a shared definition", "ts/src/intervalSet.ts",
         "  if (i + 1 < s.length && !(s[i].hi < s[i + 1].lo)) return false;\n", ""),
    ],
    "proptest": [
        (ISQRT, "drop a conjunct", "pbt/properties.rs",
         'prop_assert!(r * r <= n as u64 && (r + 1) * (r + 1) > n as u64, "isqrt({n}) = {r}");',
         'prop_assert!(r * r <= n as u64, "isqrt({n}) = {r}");'),
    ],
    "fast-check": [
        (ISQRT, "drop a conjunct", "ts/src/arith.check.ts",
         "    return r * r <= n && n < (r + 1) * (r + 1);\n  });",
         "    return r * r <= n;\n  });"),
    ],
    "tla-ts": [
        (ISQRT, "drop a conjunct", "ts/src/arith.invariants.ts",
         "  return r * r <= n && n < (r + 1) * (r + 1);",
         "  return r * r <= n;"),
    ],
}

# The Makefile's DAFNY_DIR: the dev container sets it, `make ts-setup` uses the default.
TS_PATH = f'PATH="{os.environ.get("DAFNY_DIR", pathlib.Path.home() / ".local/share/dafny/4.11.0/dafny")}:$PATH"'

# Each tool's automatic checks, as CI runs them: (name, shell command).
CHECKS = {
    "lean": [("proof and spec checks", "make verify"), ("demo check", "make demo-check")],
    "verus": [("proof and spec checks", "make verus"), ("demo check", "make verus-demo-check")],
    "flux": [("proof and contract tests", "make flux"), ("demo check", "make flux-demo-check")],
    "flux-lean": [("proof, contract tests and demo", "make flux-lean")],
    "gobra": [("proof and spec checks", "make gobra"), ("demo check", "make gobra-demo-check")],
    "perennial": [("proof and spec checks", "make goose"), ("demo check", "make goose-demo-check")],
    "lemmascript": [
        # regen refuses to merge when a generated line changed, so a spec
        # edit stops here until someone merges it by hand.
        ("regeneration", "cd ts && " + " && ".join(
            f"{TS_PATH} npx --no-install lsc gen --backend=dafny src/{f}.ts >/dev/null"
            f" && ! {TS_PATH} npx --no-install lsc regen --backend=dafny --time-limit=120 src/{f}.ts 2>&1 | grep -q '^FAILED'"
            f" && test ! -e src/{f}.dfy.merged" for f in ("arith", "intervalSet"))),
        ("Dafny proof", f"cd ts && {TS_PATH} npx --no-install lsc check --backend=dafny --time-limit=120 src/arith.ts"
                        f" && {TS_PATH} npx --no-install lsc check --backend=dafny --time-limit=120 src/intervalSet.ts"),
        ("Lean proof", "cd ts && npx --no-install lsc gen --backend=lean src/intervalSet.ts >/dev/null && lake build"),
        ("contract tests", f"cd ts && {TS_PATH} npx --no-install lsc gen --backend=dafny src/arith.contract.ts >/dev/null"
                           f" && {TS_PATH} npx --no-install lsc check --backend=dafny --time-limit=120 src/arith.contract.ts"),
        ("tests", "cd ts && node --test src/arith.test.ts"),
        ("demo check", "make ts-demo-check"),
    ],
    # The PBT demos report what they find; a check is that they still find
    # the planted isqrt bug.
    "proptest": [
        ("tests", "cargo test -q --test pbt"),
        ("demo finds the isqrt bug", "make pbt-demo 2>&1 | grep -cE '^[|] isqrt [|] (plain|informed) [|] 20/20' | grep -qx 2"),
    ],
    "fast-check": [
        ("tests", "cd ts && node --test src/arith.test.ts"),
        ("demo check", "cd ts && node demo/ports.pbt.ts"),
    ],
    "tla-ts": [
        ("model", "cd ts && npx --no-install tla src/arith.tla.ts | grep -q 'No error has been found'"),
        ("demo model finds the hang", "cd ts && npx --no-install tla demo/arith.isqrt.tla.ts | grep -q 'A loop never ends'"),
        ("model of wrong isqrts", "cd ts && npx --no-install tla src/arith.wrong.tla.ts | grep -q 'Invariant someWrongAccepted is violated'"),
    ],
}

# Files a check may regenerate, restored with the mutated file.
GENERATED = {"lemmascript": ["ts/src/arith.dfy", "ts/src/arith.dfy.gen", "ts/src/arith.contract.dfy",
                             "ts/src/arith.contract.dfy.gen", "ts/src/intervalSet.dfy", "ts/src/intervalSet.dfy.gen",
                             "ts/src/intervalSet.def.lean", "ts/src/intervalSet.types.lean", "ts/src/intervalSet.spec.lean"]}
# Leftovers a check may create, removed after each run.
LEFTOVERS = {"lemmascript": ["ts/src/arith.dfy.merged", "ts/src/arith.dfy.base"],
             "tla-ts": ["ts/src/*_TTrace_*"]}


LIMIT = 1200  # seconds per check; a check that runs longer counts as failed


def run(cmd):
    """True if `cmd` succeeds within LIMIT seconds."""
    p = subprocess.Popen(cmd, shell=True, cwd=ROOT, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL, start_new_session=True)
    try:
        return p.wait(timeout=LIMIT) == 0
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGTERM)  # the whole group: make, docker, the prover
        p.wait()
        return False


def main(tools):
    rows = []
    for tool in tools:
        checks = CHECKS[tool]
        base = [run(c) for _, c in checks]
        if not all(base):
            failed = [n for (n, _), ok in zip(checks, base) if not ok]
            sys.exit(f"{tool}: baseline check fails ({', '.join(failed)}); fix that first")
        for fn, kind, path, old, new in MUTATIONS[tool]:
            files = [path] + GENERATED.get(tool, [])
            saved = {f: (ROOT / f).read_text() for f in files}
            text = saved[path]
            assert text.count(old) == 1, (tool, kind, path)
            start = time.time()
            try:
                (ROOT / path).write_text(text.replace(old, new))
                caught = [n for n, c in checks if not run(c)]
            finally:
                for f, t in saved.items():
                    (ROOT / f).write_text(t)
                for pattern in LEFTOVERS.get(tool, []):
                    for f in ROOT.glob(pattern):
                        f.unlink()
            verdict = ", ".join(caught) if caught else "**nothing**: only review"
            rows.append(f"| {tool} | `{fn}`: {kind} | {verdict} | {time.time() - start:.0f} s |")
            print(rows[-1], flush=True)
    table = "| Tool | Weakening | Caught by | Time |\n|---|---|---|---|\n" + "\n".join(rows) + "\n"
    out = ROOT / "target" / "spec-mutations.md"
    out.parent.mkdir(exist_ok=True)
    out.write_text(table)
    print("\n" + table)


if __name__ == "__main__":
    main(sys.argv[1:] or list(MUTATIONS))
