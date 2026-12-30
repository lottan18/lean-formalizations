# Sources

The files in this project target Lean 4.33.1 and mathlib v4.33.1.

* `TwoSquares/Fourier.lean` adapts the author's cubes proof from `LottTheorems/Cubes/DifferenceBound.lean`. It retains the modulus 2N+1. The main application here only uses the weighted identity.
* The numerator lemma in `TwoSquares/Arcs.lean` adapts the author's `Squares/Dirichlet.lean`. The audit adapts Andrew Lott’s earlier axiom checker.
* `TwoSquares/Spacing.lean` collects the following lemmas from Andrew Lott’s Lean 4.33.1 adaptation of [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers) under the [Apache 2.0 license](LICENSE-Apache-2.0). This extraction changes imports, removes unrelated sections, and collects just the linear sum and divisor ingredients.
  * `WeylDefs` and `WeylFareyBasic` derive from `PaperLib/NumberTheory/Analytic/FareyArcs/Defs.lean` and `Basic.lean`. We use the definitions of nearest integer distance, the additive character, and the sine lower bound.
  * `WeylDifferencing` and `WeylInequality` derive from `PaperLib/NumberTheory/ExponentialSum/WeylDifferencing.lean` and `WeylInequality.lean`. We use the linear sum bound and its sum over a rationally approximated progression.
  * `WeylDivisorTotient` derives from `PaperLib/NumberTheory/SmoothNumbers/DivisorTotient.lean`. We use its explicit subpolynomial bound for the number of divisors.
* The five modules under `TwoSquares/Poisson` port the author's Lean 4.19 single-squares archive modules `Squares/GaussAlgebra`, `GaussBounds`, `Gaussian`, `ResidueDecomposition` and `GaussianExpansion`. The port changes namespaces and imports, updates proofs for mathlib 4.33.1 and omits unused arithmetic and Gaussian estimates. The application to two squares begins in `TwoSquares/Approximation.lean`.
