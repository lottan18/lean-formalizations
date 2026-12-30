#!/usr/bin/env python3
"""Replay the Table 1 endpoint checks in increasing order."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent

# E[j] is the last N whose reported value is j. Initial entries through
# E[39] are prerequisites. Later entries specify the tests, never bounds
# used in their own verification.
E = [
    0, 2, 5, 7, 10, 12, 15, 17, 20, 22, 34, 37, 42, 47, 52, 57,
    65, 67, 70, 72, 80, 85, 91, 96, 101, 106, 111, 117, 119, 124,
    130, 132, 137, 143, 145, 150, 156, 158, 163, 188, 198, 202, 205,
    207, 218, 222, 235, 241, 247, 252, 257, 262, 265, 268, 282, 284,
    287, 292, 300,
]
CAP = {
    198: 6, 202: 5, 205: 5, 218: 6, 222: 6, 235: 10, 241: 3, 247: 4,
    252: 3, 257: 3, 262: 3, 265: 3, 268: 3, 282: 10, 292: 3, 300: 6,
}
# Indices into E for each of the three subadditivity steps.
SUMS = {207: (42, 1), 284: (54, 1), 287: (54, 2)}


def build(tmp, name):
    binary = Path(tmp, name)
    command = [os.getenv("CXX", "c++"), "-O3", "-std=c++17",
               str(ROOT / (name + ".cpp")), "-o", str(binary)]
    subprocess.run(command, check=True)
    return binary


def test(binary, n, target, cap, want="none"):
    limit = 20000000000
    cmd = [binary, str(n), str(target), str(limit), str(cap)]
    line = subprocess.check_output(cmd, text=True).strip()
    fields = line.split()
    if (len(fields) != 8 or fields[:4] != [str(n), "target", str(target), "cap" + str(cap)]
            or fields[-1] != want):
        raise SystemExit("Unexpected search result " + repr(line))
    return int(fields[4]), int(fields[5][1:]), float(fields[6][:-1])


def controls(tmp, binary):
    subprocess.run([build(tmp, "controls")], cwd=ROOT, check=True)
    for k in range(4, 39):
        for cap in (0, 3):
            test(binary, E[k-1]+1, k, cap, "found")
            test(binary, E[k], k+1, cap)
    print("Passed 140 positive and negative checks through 163.", flush=True)


def replay(binary):
    totals = [0, 0, 0.0]
    proved = dict(enumerate(E[:40]))
    for k in range(40, 59):
        n = E[k]
        if n in SUMS:
            i, j = SUMS[n]
            if i+j != k or proved[i]+proved[j] != n:
                raise SystemExit("Invalid subadditivity step")
            print(f"N={n}   upper={k}   subadditivity at {proved[i]} + {proved[j]}")
        else:
            print(f"N={n}   testing for {k+1} points", flush=True)
            leaves, calls, secs = test(binary, n, k+1, CAP[n])
            print(f"  upper={k}   covers={leaves:,}   spans={calls:,}   {secs:.3f}s", flush=True)
            totals[0] += leaves
            totals[1] += calls
            totals[2] += secs
        proved[k] = n
    print(f"All 16 searches and 3 sums passed. {totals[0]:,} terminal covers, "
          f"{totals[1]:,} span calls, {totals[2]:.3f}s of searches.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls-only", action="store_true", help="run quick controls and stop")
    args = parser.parse_args()
    source = (ROOT / "span.cpp").read_text()
    d = re.search(r"int D\[\]=\{([0-9, ]+)\}", source)
    if not d or list(map(int, d.group(1).split(","))) != E[:-1]:
        raise SystemExit("The two copies of the span data disagree.")
    if set(E[40:]) != set(CAP) | set(SUMS) or set(CAP) & set(SUMS):
        raise SystemExit("Invalid endpoint schedule.")
    with tempfile.TemporaryDirectory() as tmp:
        binary = build(tmp, "span")
        controls(tmp, binary)
        if not args.controls_only:
            replay(binary)


if __name__ == "__main__":
    main()

