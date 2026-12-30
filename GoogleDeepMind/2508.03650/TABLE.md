# Verification of Table 1

Christian Dean, Haley Havard, Elizabeth Hawkins, Patch Heard, Andrew Lott and Alex Rice, [*Notes and computations on forbidden differences*, section 4, Table 1](https://arxiv.org/pdf/2508.03650v1#page=6).

Write D(N) for the largest cardinality of a subset of an interval of N consecutive integers containing no two elements whose difference is a positive square.

## What Lean proves

[Table1.csv](Table1.csv) compares the published values with the bounds obtained in Lean. The lower bound agrees with the paper for every N from 1 through 300. The lower and upper bounds agree for every N from 1 through 224. At 282 the bounds are 54 and 60. At 300 they are 58 and 65. The theorem names and their axiom dependencies appear in [TableAudit.txt](TableAudit.txt).

Google DeepMind's formalization establishes the first 72 entries. Its files under `Papers` are unchanged. The additional proofs are in [LottTable.lean](LottTable.lean), [LottBounds.lean](LottBounds.lean) and their imports. The main statements are `Lott.SquareTable.exact_prefix` and `Lott.SquareTable.checked_bounds`.

## Comparison with the paper

We use the graph of section 4, translating the least element of a putative example to zero. The 54-element set for N = 269 is the example printed in the paper. Other witnesses may differ from the sets found in the original search. Lean verifies the size, range and differences of each list.

The paper used MaxCliqueDyn. For the upper bounds here we branch on whether a point belongs to the set. At a terminal node we cover the remaining candidates by singletons, pairs or triples in which all pairwise differences are squares. At most one point can be chosen from each such set. Where possible we use an earlier interval bound and cover the points outside that interval. Translation and reflection let us reuse proofs. The kernel checks the covers, both branches at every split and every application of a previous bound. The search programs only produce certificates.

Subadditivity gives the right endpoints 207, 284 and 287 from the bounds at 205 and 282 together with D(2) = 1 and D(5) = 2.

## Outstanding Lean checks

The formal verification of Table 1 is partially complete. I will finish checking the remaining upper bounds in Lean when more time and computing resources are available.

The theorem `complete_iff` reduces equality on the entire table to the following 8 upper bounds. An open entry in the CSV records the gap between the two Lean bounds.

| N | Upper bound required |
| ---: | ---: |
| 235 | 46 |
| 241 | 47 |
| 247 | 48 |
| 252 | 49 |
| 257 | 50 |
| 262 | 51 |
| 282 | 54 |
| 300 | 58 |

The [checkpoint](Certificates/Paused.csv) records the search parameters and the number of proof files checked at the time of the pause. The reductions for 241, 257 and 262 passed individually, but each depends on earlier upper bounds that remain open. For 300, all 58 parts passed and the final reduction was still running. For 282, generation itself was incomplete. These partial checks are kept separate from the verified results in Table 1.

## Reproduction

Run `sh check-table.sh` in this directory with the pinned Lean 4.36.0 toolchain, Python 3.9 or later and a C++17 compiler on a little-endian machine. Set `JOBS` to control how many independent Lean files are checked at once. The default is three. Allow time and disk space for the generated proofs. The final check compares all 300 printed triples and the theorem dependencies with the saved results.

[Manifest.csv](Certificates/Manifest.csv) specifies the search parameters and the SHA-256 digest of each group of generated Lean files. [replay.py](Certificates/replay.py) regenerates the files in a temporary directory inside `.lake`, verifies their digests, then invokes Lean on every part. This keeps the distributed sources small. The digest is a reproducibility check. The proofs use no external checker axiom.

## Independent numerical checks

Two C++ programs agree with every reported value. [ModFour](Native/ModFour/METHOD.md) enumerates residue classes modulo four. Its [results](Native/ModFour/results.csv) include 17 direct searches or reductions to earlier intervals, and three sums. All counters were reproduced in a separate run. [Span](Native/Span/README.md) starts from the upper bounds through 188 and checks the other 16 searches in order. Its [summary](Native/Span/summary.txt) lists the interval and branching counts. Neither computation is used as a theorem in Lean.
