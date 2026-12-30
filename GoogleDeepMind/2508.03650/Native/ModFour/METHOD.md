# Upper bounds for the square-difference table

The calculation concerns Table 1 of Dean, Havard, Hawkins, Heard, Lott and Rice, arXiv:2508.03650v1. Write D(N) for the largest size of a subset of an interval of N consecutive integers having no two elements whose difference is a positive square. The program checks the upper endpoints of the twenty constant ranges from 164 through 300. Monotonicity gives the corresponding upper bounds at intermediate lengths.

**This is a separate C++ verification.** It does not add any kernel-checked Lean theorem. The code uses integer decisions throughout and needs no solver, certificate or input table. Elapsed times play no role in the search.

## Reproducibility

Compile with a C++17 compiler supporting unsigned 128-bit integers. Run the entire calculation on one core with

```sh
clang++ -std=c++17 -O3 ModFour.cpp -o ModFour
./ModFour > all.csv && python3 check_replay.py all.csv
```

For two cores run `./ModFour --part1 > part1.csv` and `./ModFour --part2 > part2.csv` independently. Confirm that both commands exit successfully, then run `python3 check_replay.py part1.csv part2.csv`. The Python comparison with `results.csv` is optional. It checks reproducibility of the search counters and requires only the standard library.

The command `./ModFour 188 39` checks D(188) ≤ 39 directly. In single-bound mode the search makes no use of earlier upper bounds. Some individual searches can therefore be much slower. Exit status 0 means success, 1 indicates a counterexample and 2 indicates an invalid invocation or an unavailable prerequisite.

## Reduction

Translate the least element of a putative counterexample to zero and work in the interval from 0 through N−1. No positive square can remain. Write an integer as 4j+r with 0 ≤ r < 4. Within a single residue class the square-difference condition on the integers is precisely the same condition on their indices j. Opposite classes have no edges between them, since their differences are 2 modulo 4.

Choose the first largest class in the order 0, 1, 2, 3. Denote it by A, its residue by r and its size by h. Denote the other classes by B, C and D in cyclic order after A. For an upper bound K the target size is K+1. We must have 4h−r ≥ K+1, and each class earlier than A in the original order has size at most h−1. Enumerate all admissible choices of A of size h in increasing order. Remove their odd square neighbors from B and D. When r is zero, force zero in A. In the other cases allowing zero to be omitted only enlarges the search.

The residual graph has possible cross edges only from B to C and C to D. Compute the independence numbers of B and D separately, imposing the remaining size caps. For C either solve exactly, partition into short intervals and sum the individual upper bounds, or use the cap. Prune if the sum is too small. Otherwise choose a vertex in B or D and consider its closed neighborhood *within that class*. Branch on the first selected member of the neighborhood and remove its neighbors. Also allow the entire neighborhood to be missed. In this last case the independence number within the class falls by at least one since the center can be adjoined to any independent set outside its closed neighborhood. This exhausts all possibilities.

Each exact single-class calculation uses at most 75 indices. A maximum independent set meets every closed neighborhood. Branch on its first selected member. If the open neighborhood is a clique, some maximum independent set contains the center, by exchanging its unique selected neighbor if necessary. Short masks use the usual include-or-omit recurrence. The cache compares complete masks after translating their least index to zero.

## Endpoint reductions

For seven endpoints an earlier bound D(L) ≤ K−1 with 2L > N forces at least two of the K+1 selected elements into each of the first and last N−L positions. Reflect the set if necessary so that the first gap is at most the last gap, then translate again to zero. Pin the first two and last two elements as 0, a, c, d. Enumerate 2 ≤ a < N−L, L+a ≤ d < N and a ≤ d−c ≤ d−L, rejecting any square difference. All remaining elements must lie strictly between a and c. Count the four pinned elements in the original class sizes. These seven endpoints give 35 admissible quadruples in total.

Three further bounds follow by cutting an interval into two parts. Use D(205)+D(2) for 207, D(282)+D(2) for 284 and D(282)+D(5) for 287. The program checks D(2) ≤ 1 and D(5) ≤ 2 directly.

## Output

In `results.csv` a zero in `previous` denotes a direct calculation. A positive value is L in the preceding argument. A negative value −q denotes the interval split of lengths N−q and q. The three counters count choices of A, those surviving the first capacity test and calls to the residual search. They exclude internal calls to the single-class solver. The final column gives PASS for a completed search and SPLIT for an arithmetic consequence. The seconds column records local elapsed times, summed over separate residue runs where applicable.

The program's detailed CSV separates choices of the four endpoints, residue r and class size h. Times there are cumulative within one endpoint N. It prints the final bound for each N, including the arithmetic consequences, to standard error.
