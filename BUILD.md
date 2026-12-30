# Checking the paper projects

Install elan so each directory selects the version in its `lean-toolchain`. Run the commands in the indicated working directory. The packages use several Lean versions and build independently. The verification script for Squares also requires Python 3. For a mathlib project, `lake exe cache get` can save compilation time. Fetching the pinned dependencies requires network access the first time.

| Working directory | Commands |
| --- | --- |
| `Squares` | `(cd squares_lean && lake exe cache get) && sh verify.sh` |
| `Cubes`, `Simplex`, `TwoSquares`, `Combinatorics` or `PrimeProgressions` | `lake exe cache get && sh check.sh` |
| `OddPowers`, `SchurLike` or `FunctionFieldBourgain` | `lake build && lake env lean Audit.lean` |
| `GroupIntersective436` | `lake build GroupIntersective GroupIntersective.Obstruction GroupIntersective.ExceptionalRepair && lake env lean Audit.lean` |
| `FunctionFieldSarkozy` | `lake build FunctionFieldSarkozy FunctionFieldSarkozy.Obstruction && lake env lean Audit.lean && lake env lean AuditExtras.lean` |
| Each numbered project inside `GoogleDeepMind` | `lake build && lake env lean Audit.lean` |
| `GoogleDeepMind/Background` | `lake build && lake env lean AuditWeil.lean && lake env lean AuditMeans.lean` |
| Each directory inside `TheoremPackages` | `lake build && lake env lean Audit.lean` |

[GroupIntersective436](GroupIntersective436/Audit.txt) contains the joint verification with the required background theorems. [GroupIntersective](GroupIntersective/Audit.txt) preserves the earlier reduction on the older toolchain. Both directories use the same commands.

For the additional Table 1 certificates run `sh check-table.sh` in `GoogleDeepMind/2508.03650`. The [verification note](GoogleDeepMind/2508.03650/TABLE.md) explains the bounds in the CSV. The Google project’s original build covers its supplied modules only.

For all ten standalone packages, run `sh check.sh` in `TheoremPackages`. To select one package, supply its folder name as the argument.

To check the nonlinear example separately, run `lake env lean LatticeExample.lean` in `PrimeProgressions`. See [PrimeProgressions/NAMED_RESULTS.md](PrimeProgressions/NAMED_RESULTS.md) to build the `NamedResults` target and replay its module. The covering and Ramsey calculations include large finite kernel checks. Allow extra time for a clean build.

