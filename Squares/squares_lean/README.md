# Lean formalization of the square van der Corput manuscript

This project formalizes the upper bound, lower bound, and Sárközy corollary in
*The optimal van der Corput property for squares* by Steve Fan and Andrew Lott.
See [the paper](https://arxiv.org/abs/2610.07765).

## Main results

The definitions in `Squares/Statements.lean` specify the claims; separate
proofs establish them:

| Result | Lean theorem |
| --- | --- |
| Upper bound, Theorem 1.1 | `Squares.upperBoundClaim` |
| Lower bound, Theorem 1.3 | `Squares.LowerTheorem.lowerBoundClaim` |
| Sárközy corollary, Corollary 1.2 | `Squares.sarkozyClaim` |

The witnesses are actual finite real cosine polynomials with frequencies
`n²`, nonnegative at every real argument and equal to one at zero. Coefficients
may have either sign. The constants and sufficiently-large thresholds are
existential; the results do not claim a practical numerical threshold.

## Reproduce the checks

Install Lean using elan, then run from this directory:

```sh
lake update
lake exe cache get
./check.sh
```

Lean 4.19.0 and mathlib v4.19.0 are pinned by the included toolchain,
Lake configuration, and manifest. The `ExternalPNT` library is built from the
included sources. No external precompiled proof artifacts are required.

`check.sh` builds the project and runs `Audit.lean`. The audit identifies every
theorem by its source module, including private helpers and the vendored prime
number theorem, and traverses its dependencies. It rejects `sorryAx` and every
axiom except Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.
The final build and audit logs and source hashes are included.

## Proof organization

| Files | Content |
| --- | --- |
| `Mobius`, `DivisorBound`, `PrimeEstimates`, `ArithmeticWeights`, `TailProduct`, `ArithmeticApproximation`, `UpperParameters` | Signed dilation weights, exact inversion, actual averaged multiplicative weights, complete-sum estimates, and eventual parameter bounds. |
| `DivisorRoot`, `GaussAlgebra`, `GaussBounds`, `GaussReduction` | The least square-divisibility root; quadratic Gauss sums; the primitive bound including even moduli; exact reduced-modulus identities. |
| `Gaussian`, `ResidueDecomposition`, `GaussianExpansion`, `Dirichlet` | Gaussian integral and Fourier transform, quarter-sector positivity, Poisson summation, uniform remainder and cutoff bounds, and rational approximation. |
| `UpperConstruction`, `UpperError`, `UpperAsymptotic`, `UpperTheorem` | The actual finite witness, normalization, error absorption, and the final upper bound. |
| `Polynomial`, `LocalMeasure`, `CompoundPoisson`, `LowerMeasure` | Coefficient bounds, positive prime-power probability distributions, dyadic mixtures, compound Poisson laws, finite convolution, and the valuation budget. |
| `Harnack`, `LowerAnalytic`, `LowerAsymptotic`, `LowerTheorem` | Harnack from Schwarz's lemma, sector transport, the exponential-polynomial comparison, parameter estimates, and the final lower bound. |
| `Chebyshev`, `ExternalPNT/` | Chebyshev estimates, Wiener–Ikehara, and the prime number theorem in a fixed reduced residue class. |
| `Corollary`, `Asymptotic` | Finite Fourier orthogonality and Parseval, the square-difference-free cardinality bound, and the asymptotic corollary. |

The probability construction uses discrete probability laws on rational
numbers. Evaluating the periodic polynomial on their real images gives the
same integrals and atom estimates as the circle formulation. The Gauss-square
identity determines the needed local character normalization without assuming
a choice of sign for the classical Gauss sum. The divisor-completion tail uses
an elementary small/large prime split in place of estimates for the nth prime.

## Sources and licensing

The proof-preserving Lean 4.19 backports in `ExternalPNT/` come from
[WanfangChen/Erdos](https://github.com/WanfangChen/Erdos), commit
`97cf619ff3621df225fce2918ff0adaa0d208275`. Its Wiener–Ikehara support files
originate in [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd).
The provenance details and Apache-2.0 license are included in `ExternalPNT/`.
`Squares/Chebyshev.lean` retains its upstream mathlib copyright and provenance.

## Motivational probability discussion in the draft

The rigorous deterministic construction does not require the following
literal statements from the motivational discussion:

- A random integer supported on finitely many primes can have the proposed
  divisibility probabilities only for integers supported on that prime set.
- At `u = 0`, the proposed rough-prime valuation is not finite almost surely;
  the probabilistic interpretation uses `0 < u ≤ 1`. The endpoint does not
  affect the defining integral.
- The earlier identification of `d^(-α)` with `β_d(u)` needs the stated
  smoothness threshold `y = Y²` and exponent `α = c₀/Y`.

These statements are not introduced as assumptions or claimed as theorems.
