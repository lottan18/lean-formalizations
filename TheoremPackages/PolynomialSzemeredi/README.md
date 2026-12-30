# Bergelson–Leibman and Szemerédi

Polynomial multiple recurrence for measure-preserving actions of the additive group of a countable commutative ring free of finite rank over ℤ on a standard Borel probability space. Finite consequences include polynomial van der Waerden, multidimensional polynomial Szemerédi in integer boxes and the ordinary arithmetic-progression theorem.

## Statements

| Import `PolynomialSzemeredi` | Original declaration |
| --- | --- |
| `PolynomialSzemeredi.polynomial_van_der_waerden` | `Progressions.Named.polynomial_van_der_waerden` |
| `PolynomialSzemeredi.polynomial_multiple_recurrence` | `Progressions.Named.polynomial_multiple_recurrence` |
| `PolynomialSzemeredi.polynomial_szemeredi` | `Progressions.Named.polynomial_szemeredi` |
| `PolynomialSzemeredi.multidimensional_szemeredi` | `Progressions.Named.multidimensional_szemeredi` |
| `PolynomialSzemeredi.szemeredi` | `Progressions.Named.szemeredi` |
| `PolynomialSzemeredi.uniform_polynomial_count` | `Progressions.Named.uniform_polynomial_count` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the PrimeProgressions project.
