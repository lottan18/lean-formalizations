# Dense model, Gowers–Cauchy–Schwarz and concatenation

A dense model on a finite probability space with uniform measure, a local cube inequality, and the bounded multiaffine case of Kravitz–Kuca–Leng used for the narrow progression argument. The concatenation statement uses the variable and fixed boxes from the application, with M ≥ H^(2m+1). For each slope, the selected monomial has nonzero coefficient in every coordinate.

## Statements

| Import `FiniteTransference` | Original declaration |
| --- | --- |
| `FiniteTransference.dense_model` | `Progressions.Named.dense_model` |
| `FiniteTransference.gowers_cauchy_schwarz` | `Progressions.Named.gowers_cauchy_schwarz` |
| `FiniteTransference.bounded_concatenation` | `Progressions.Named.bounded_concatenation` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the PrimeProgressions project.
