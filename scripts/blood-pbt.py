#!/usr/bin/env python3
"""The Blood properties (blood/fv/props_tests.blood), against the planted
bugs of blood/demo: for each property, how many of RUNS independent runs of
up to CASES cases find a failure, the median number of cases to the first
one, one counterexample after shrinking, and the kinds of failure seen.

Run r draws its cases from seeds r*CASES .. r*CASES+CASES-1. Blood's test
runner stops a run at its first failure and shrinks it.

    make blood-pbt-demo
"""
import os
import shutil
import re
import statistics
import subprocess
import sys
import time

RUNS = 20
CASES = 10_000
TESTS = [f"{f} {g}" for f in ("isqrt", "lower_bound", "IntervalSet") for g in ("plain", "informed")]

FAIL = re.compile(r"^\s+fail cases=(\d+) seed=(\d+): (.*)$", re.M)


def run(demo: str, test: str, r: int) -> tuple[int | None, str | None, str | None]:
    """Cases to the first failure, its kind and its shrunk draws, or Nones."""
    out = subprocess.run(
        ["blood", "test", "-k", test, "--seeds", f"{r * CASES}:{CASES}"],
        cwd=demo, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        env={**os.environ, "BLOOD_NO_VERDICT_CACHE": "1"},
    ).stdout
    if "picked=1 executed=1" not in out:
        sys.exit(f"{test}: the test did not run:\n{out}")
    m = FAIL.search(out)
    if not m:
        return None, None, None
    # Blood replays failures it has stored before new cases; a sweep must not.
    if int(m.group(2)) != r * CASES + int(m.group(1)) - 1:
        sys.exit(f"{test}: run {r} failed at seed {m.group(2)}, outside its sweep:\n{out}")
    shrunk = re.search(rf"^\s+reduced: bt1_\d+_fv\.{re.escape(test)}_\d+_(\S+)$", out, re.M)
    kind = re.sub(r"\d+", "", m.group(3)).strip()
    return int(m.group(1)), kind, shrunk.group(1).replace("_", " ") if shrunk else None


def main() -> None:
    blood = os.path.join(os.path.dirname(__file__), "..", "blood")
    demo = os.path.join(blood, "demo")
    for shared in ("props_tests.blood", "pump_tests.blood", "unit_tests.blood"):
        shutil.copy(os.path.join(blood, "fv", shared), demo)
    print("| Function | Generator | Runs that fail | Median cases to failure | Shrunk draws | Kinds of failure seen | Time |")
    print("|---|---|---|---|---|---|---|")
    for test in TESTS:
        start = time.time()
        results = [run(demo, test, r) for r in range(RUNS)]
        firsts = sorted(n for n, _, _ in results if n is not None)
        kinds = sorted({k for _, k, _ in results if k})
        shrunk = next((s for _, _, s in results if s), "–")
        median = str(int(statistics.median_low(firsts))) if firsts else "–"
        function, generator = test.split(" ")
        print(f"| {function} | {generator} | {len(firsts)}/{RUNS} | {median} | `{shrunk}` | "
              f"{', '.join(f'`{k}`' for k in kinds) or '–'} | {time.time() - start:.0f}s |", flush=True)


if __name__ == "__main__":
    main()
