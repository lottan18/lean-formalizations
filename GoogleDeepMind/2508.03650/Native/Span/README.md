# Independent checks of the square-difference table

This code checks the upper endpoints of Table 1 in Dean, Havard, Hawkins,
Heard, Lott and Rice, [*Notes and computations on forbidden differences*](https://arxiv.org/abs/2508.03650v1),
§4. The paper is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The search here uses a different branching order and interval bounds.

The input consists of the earlier upper bounds through `D(S,188) ≤ 39`.
They are listed in `run.py` as `E[1]` through `E[39]`, where the bound is
`D(S,E[j]) ≤ j`. This bundle performs a native computation conditional on
those earlier bounds. Lean verification is separate.

## Run

Use Python 3.9 or later and a C++17 compiler with GCC or Clang builtins.
The runner uses only the standard libraries. In this directory, run

```sh
python3 run.py
```

To run only the quick controls, use `python3 run.py --controls-only`.
The runner uses `c++` unless `CXX` names another compiler executable.
It builds in a temporary directory and runs one search at a time. All
witnesses and interval data are included. No network or Lean installation
is needed.

The 16 searches run in increasing order of endpoint. Subadditivity handles
207 = 205 + 2, 284 = 282 + 2 and 287 = 282 + 5. This accounts for all
remaining rows, including the last endpoint at 300. The script stops on a
counterexample, a search limit, a failed control or an inconsistent schedule.

The reference run used about 499 seconds of search time, summed over all
endpoints. `summary.txt` records the individual counts and timings. They
come from the original runs, which included concurrent jobs and additional
progress logging. Times vary by machine and load.

## Search and checks

For a proposed upper bound `k`, the solver asks whether `K = k + 1`
points can avoid positive square differences in an interval of length
`N = E[k]`. Translate the first point to 0. For ordered points the
already available upper bound at `E[j]` gives

```text
x[i+j] - x[i] ≥ E[j].
```

A shorter span would place these `j+1` points in an interval of length
`E[j]`. The span array in C++ uses the name `D`. At target `K` the search
only reads indices up to `K-2`. In particular the bound under test cannot
participate in its own pruning.

The last point is at least `E[K-2]+2` because two points cannot differ by
one. For each possible last point, `ends` successively bounds the two
unassigned extremes from the already fixed points. It may reflect the
set to keep the lexicographically smaller list of gaps. Once the number
of choices exceeds a threshold, or 12 points have been assigned, `go`
can take over. It exhausts both inclusion and exclusion of a vertex.
A cover by at most `q-1` conflict cliques rules out `q` remaining points.
The cliques are singletons, pairs at square distance, or triples whose
three pairwise distances are squares. Failing to find a cover only means
the search continues.

The controls compare the solver with exhaustive subset enumeration on
2,000 small induced graphs, test the 39 explicit larger witnesses at
four branching thresholds, and perform 140 positive and negative checks
on known earlier rows. The lists in `witnesses.txt` are independently
found examples, one row per left endpoint, with the interval length and
cardinality followed by the points in one-based coordinates.

