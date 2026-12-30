# Lê–Liu–Wooley inverse theorem

The normalized large-sum implication for maximal shadow exponents satisfying `StarMax`, including η = 0. The proof first obtains a fixed accuracy, then uses the ε-free estimate. This is the form of [Lê–Liu–Wooley, Theorem 3.1](https://arxiv.org/pdf/1311.0892#page=11) in WeylStatements.lean.

## Statements

| Import `FunctionFieldInverse` | Original declaration |
| --- | --- |
| `FunctionFieldInverse.inverse` | `FunctionFieldBourgain.llw` |
| `FunctionFieldInverse.preliminary` | `FunctionFieldBourgain.preliminary` |
| `FunctionFieldInverse.epsilon_free` | `FunctionFieldBourgain.epsilonfree` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the FunctionFieldBourgain project.
