"""Compare one full execution or two partitioned executions with results.csv.

Run the verifier itself first and check its exit code. This script checks
the reproducibility of the integer counters. It cannot certify the math.
"""
import csv
from collections import defaultdict
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def rows(path):
    with open(path, encoding="utf-8", newline="") as handle:
        yield from csv.DictReader(handle)


def compare(paths):
    require(len(paths) in (1, 2),
            "usage: python3 check_replay.py all.csv | part1.csv part2.csv")
    keys = ("patterns", "survivors", "path_nodes")
    seen = set()
    totals = defaultdict(lambda: [0, 0, 0])
    elapsed = defaultdict(float)
    for path in paths:
        tiny = set()
        for row in rows(path):
            n = int(row["N"])
            k = int(row["K"])
            prev = int(row["previous"])
            require(row["result"] == "PASS", f"failure at {n}")
            if n in (2, 5):
                require(k == (1 if n == 2 else 2), "wrong small bound")
                tiny.add(n)
                continue
            ident = tuple(row[field] for field in
                ("N", "K", "previous", "second", "penultimate", "last",
                 "residue", "max_size"))
            require(ident not in seen, f"duplicate record {ident}")
            seen.add(ident)
            values = totals[n, k, prev]
            for j, key in enumerate(keys):
                values[j] += int(row[key])
            elapsed[n] = max(elapsed[n], float(row["seconds"]))
        require(tiny == {2, 5}, f"small cases missing in {path}")
    bounds = {2: 1, 5: 2}
    table = Path(__file__).with_name("results.csv")
    for row in rows(table):
        n = int(row["N"])
        k = int(row["upper"])
        prev = int(row["previous"])
        if prev < 0:
            require(bounds[n + prev] + bounds[-prev] <= k, f"split at {n}")
            require(row["status"] == "SPLIT", f"split status at {n}")
        else:
            if prev:
                require(bounds[prev] < k, f"anchor prerequisite at {n}")
            require(row["status"] == "PASS", f"incomplete reference at {n}")
            actual = totals.pop((n, k, prev), None)
            require(actual == [int(row[key]) for key in keys],
                    f"counters differ or missing at {n}: {actual}")
        bounds[n] = k
        print(f"{n:3d}  {k:2d}  {row['status']:5s}  {elapsed[n]:8.4f}s")
    require(not totals, "unexpected records")
    print(f"All counters match. Summed elapsed time {sum(elapsed.values()):.4f}s.")


if __name__ == "__main__":
    compare(sys.argv[1:])
