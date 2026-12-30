# Sources and adaptations

The Formal Papers Authors released the following Lean modules under Apache 2.0 at revision [73c76b4ba5589d4214cc55baeacc7d3984d29c86](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Analytic). Their release uses Lean 4.36.0. This package uses Lean 4.33.1.

| File under `PaperLib/NumberTheory/Analytic/` | Use in the proof |
| --- | --- |
| `FareyArcs/Defs.lean` | Additive character and reciprocal-distance bounds |
| `FareyArcs/Basic.lean` | Character-sum estimates |
| `FareyArcs/ReciprocalSum.lean` | Reciprocal sums at rational approximants |
| `WeylSum/Basic.lean` | Finite sums and iterated differences |
| `WeylSum/Differencing.lean` | Weyl differencing and the monomial inequality. The port supplies the extra nonnegativity argument required by the 4.33.1 product inequality. |

The divisor-count bound in `TauCeti/NumberTheory/ArithmeticFunction/DivisorBounds.lean` is an extract from the PrimeNumberTheoremAnd and Tau Ceti contributors' Apache 2.0 proof. It includes the small-prime estimate and its application, with two product-inequality names changed for 4.33.1. [Original source](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/ArithmeticFunction/DivisorBounds.lean)

`CubicWeyl.lean` adapts the differencing proof to add an arbitrary real linear term. The proof removes this term after two forward differences, so the divisor and reciprocal-sum estimates are uniform in the linear coefficient. It specializes the degree-`k` estimate to `k = 3`. This is a classical input cited in Fan, Lott, Magyar, Matolcsi and Ruzsa, equation (32). [Cubes manuscript](https://arxiv.org/html/2611.05267v2#S4.SS3)

All copied and adapted code is distributed under the Apache License, Version 2.0. The license is included in `LICENSE`.

Run `lake exe cache get` and `lake build CubicWeyl` from this directory with the toolchain specified in `lean-toolchain`. Lean 4.33.1 checked all six dependency modules and the new proof. The integer endpoint theorem is `CircleMethod.cubicWeyl_with_linear_twist`. For real `Y ≥ 1`, `CircleMethod.cubicWeyl_real_cutoff` sums through `⌊Y⌋` and evaluates the bound at `Y`. Lean reports exactly `propext`, `Classical.choice`, and `Quot.sound` as the axioms of each theorem.

The optional PaperLib 4.36.0 adapter was excluded from this snapshot. Its source delegates to `ExponentialSum.exists_pos_norm_cubicCompleteSum_hua1940_le`, with coprime leading coefficient, integer linear twist, and a `q^(2/3+ε)` bound. This adapter has not been built in the 4.33.1 project. [Upstream proof](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/ExponentialSum/CubicCompleteSum.lean)
