# Kneser’s addition theorem

Samuel Schlesinger’s proof for nonempty finite subsets of abelian groups, ported to Lean 4.33.1. Includes the stabilizer formulation and the finite-family inequality. The source revision and Apache 2.0 license are included.

## Statements

| Import `Kneser` | Original declaration |
| --- | --- |
| `Kneser.addition` | `Cslib.Combinatorics.Additive.kneser_add_le` |
| `Kneser.finite_family` | `Cslib.Combinatorics.Additive.kneser_sum_finset_le` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the Combinatorics project.
