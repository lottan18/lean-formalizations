# Andrew Lott · Lean formalizations

> **AI Disclosure**
>
> The Lean formalizations produced for this project are 100% AI-generated. OpenAI Codex generated the accompanying notes from the Lean proofs and their verification output. Codex also created and organized this repository.
>
> **Project credit**  Codex (6.3 Astra Ultra)
>
> Third-party formalizations, libraries, and other contributions are credited separately.

**Lean has verified the listed main results for 15 of the 16 papers.** The only incomplete formalization is *Notes and computations on forbidden differences*. Completing Table 1 reduces to [eight upper bounds](GoogleDeepMind/2508.03650/TABLE.md#outstanding-lean-checks).

The audits trace each proof through all its dependencies, including imported theorems, to at most three standard Lean axioms — propositional extensionality (`propext`), the axiom of choice (`Classical.choice`) and quotient soundness (`Quot.sound`).

Each README contains a summary of the results, brief notes on the proof and links to the Lean declarations.

[Verification records](STATUS.md) · [Build instructions](BUILD.md)

## Papers

| Paper | arXiv | Lean | Notes |
| --- | --- | --- | --- |
| [The pigeonhole principle and multicolor Ramsey numbers](arxiv/2108.08410/README.md) | [2108.08410](https://arxiv.org/abs/2108.08410) | [Source](Combinatorics/Early/RamseyResults.lean) | [README](arxiv/2108.08410/README.md) |
| [Schur’s theorem in integer lattices](arxiv/2112.03127/README.md) | [2112.03127](https://arxiv.org/abs/2112.03127) | [Source](GoogleDeepMind/2112.03127/Papers/arxiv_2112_03127/MainTheorem.lean) | [README](arxiv/2112.03127/README.md) |
| [Computations and observations on congruence covering systems](arxiv/2208.09720/README.md) | [2208.09720](https://arxiv.org/abs/2208.09720) | [Source](Combinatorics/Early/CoverSummary.lean) | [README](arxiv/2208.09720/README.md) |
| [The sum-product problem for small sets](arxiv/2307.06874/README.md) | [2307.06874](https://arxiv.org/abs/2307.06874) | [Source](Combinatorics/Early/SumProductTable.lean) | [README](arxiv/2307.06874/README.md) |
| [Polynomial configurations in dense subsets of the prime lattice](arxiv/2504.14424/README.md) | [2504.14424](https://arxiv.org/abs/2504.14424) | [Source](PrimeProgressions/Progressions/PrimeLattice.lean) | [README](arxiv/2504.14424/README.md) |
| [Polynomial progressions in the generalized twin primes](arxiv/2505.17375/README.md) | [2505.17375](https://arxiv.org/abs/2505.17375) | [Source](PrimeProgressions/Maynard/Conclusions.lean) | [README](arxiv/2505.17375/README.md) |
| [Notes and computations on forbidden differences](arxiv/2508.03650/README.md) · **Partially complete** | [2508.03650](https://arxiv.org/abs/2508.03650) | [Source](GoogleDeepMind/2508.03650/Audit.lean) | [README](arxiv/2508.03650/README.md) |
| [Sárközy’s theorem in $\mathbb{F}_q[t]$ via the van der Corput property](arxiv/2510.27581/README.md) | [2510.27581](https://arxiv.org/abs/2510.27581) | [Source](FunctionFieldSarkozy/FunctionFieldSarkozy/Bridge.lean) | [README](arxiv/2510.27581/README.md) |
| [Extensions of the Furstenberg–Sárközy theorem via the arithmetic level-$d$ inequality](arxiv/2605.16216/README.md) | [2605.16216](https://arxiv.org/abs/2605.16216) | [Source](GroupIntersective436/GroupIntersective/RiceWeil.lean) | [README](arxiv/2605.16216/README.md) |
| [Bourgain’s $L^2$ pointwise ergodic theorem over function fields](arxiv/2605.28997/README.md) | [2605.28997](https://arxiv.org/abs/2605.28997) | [Source](FunctionFieldBourgain/FunctionFieldBourgain/Arxiv.lean) | [README](arxiv/2605.28997/README.md) |
| [The van der Corput property for sums of two squares](arxiv/2606.29185/README.md) | [2606.29185](https://arxiv.org/abs/2606.29185) | [Source](TwoSquares/TwoSquares/PaperResults.lean) | [README](arxiv/2606.29185/README.md) |
| [Refined upper bounds on Schur-like numbers](arxiv/2608.03661/README.md) | [2608.03661](https://arxiv.org/abs/2608.03661) | [Source](SchurLike/SchurLike/Main.lean) | [README](arxiv/2608.03661/README.md) |
| [Power-saving density bounds for $K$-point configurations in $\mathbb{Z}^d$](arxiv/2609.13126/README.md) | [2609.13126](https://arxiv.org/abs/2609.13126) | [Source](Simplex/LottTheorems/Simplex/Main.lean) | [README](arxiv/2609.13126/README.md) |
| [The Furstenberg–Sárközy theorem for sums of an even number of odd powers](arxiv/2609.16595/README.md) | [2609.16595](https://arxiv.org/abs/2609.16595) | [Source](OddPowers/OddPowers/Modern.lean) | [README](arxiv/2609.16595/README.md) |
| [The optimal van der Corput property for squares](arxiv/2610.07765/README.md) | [2610.07765](https://arxiv.org/abs/2610.07765v3) | [Source](Squares/PaperStatements.lean) | [README](arxiv/2610.07765/README.md) |
| [On the van der Corput property for cubes](arxiv/2611.05267/README.md) | [2611.05267](https://arxiv.org/abs/2611.05267) | [Source](Cubes/CheckStatements.lean) | [README](arxiv/2611.05267/README.md) |

**Table 1 of *Notes and computations on forbidden differences*.** Lean verifies the exact values through $N = 224$ and all lower bounds through $N = 300$. I will complete the remaining upper bounds in Lean when more time and computing resources are available.

## Major theorem imports

The [standalone packages](TheoremPackages/README.md) collect background theorems used in the papers. Each package has its own Lake project, toolchain, source files and axiom audit. The links in the first column give the precise statements and credits.

| Result | Lean import | Example declaration |
| --- | --- | --- |
| [Vinogradov’s mean value theorem, all degrees and moments](TheoremPackages/Vinogradov/README.md) | `import Vinogradov` | `Vinogradov.mean_value` |
| [Bergelson–Leibman polynomial recurrence and polynomial van der Waerden](TheoremPackages/PolynomialSzemeredi/README.md) | `import PolynomialSzemeredi` | `PolynomialSzemeredi.polynomial_multiple_recurrence` |
| [Multidimensional polynomial Szemerédi and ordinary Szemerédi](TheoremPackages/PolynomialSzemeredi/README.md) | `import PolynomialSzemeredi` | `PolynomialSzemeredi.polynomial_szemeredi` |
| [Modern Weyl bounds and cubic sums with a linear twist](TheoremPackages/WeylSums/README.md) | `import WeylSums` | `WeylSums.modern` |
| [Freiman’s 3k − 4 and 3k − 3 theorems](TheoremPackages/Freiman/README.md) | `import Freiman` | `Freiman.three_k_minus_three` |
| [Kim’s lattice and two-step flag means](TheoremPackages/KimMeans/README.md) | `import KimMeans` | `KimMeans.flags` |
| [Kitaoka’s representation bound for a fixed lattice simplex](TheoremPackages/Kitaoka/README.md) | `import Kitaoka` | `Kitaoka.lower_bound` |
| [Lê–Liu–Wooley inverse theorem over function fields](TheoremPackages/FunctionFieldInverse/README.md) | `import FunctionFieldInverse` | `FunctionFieldInverse.inverse` |
| [Fettes–Kramer–Radziszowski bound R₄(3) ≤ 62](TheoremPackages/RamseyFour/README.md) | `import RamseyFour` | `RamseyFour.bound` |
| [Dense model theorem and Gowers–Cauchy–Schwarz inequality](TheoremPackages/FiniteTransference/README.md) | `import FiniteTransference` | `FiniteTransference.dense_model` |
| [Bounded multiaffine case of Kravitz–Kuca–Leng](TheoremPackages/FiniteTransference/README.md) | `import FiniteTransference` | `FiniteTransference.bounded_concatenation` |

### Prime progressions and gaps

In [PrimeProgressions](PrimeProgressions/NAMED_RESULTS.md), `import NamedResults` gives access to the following consequences of the paper proofs. The [proof credits](PrimeProgressions/NAMED_RESULTS.md#lean-proof-credits) identify the imported sieve, prime number theorem, Bombieri–Vinogradov and numerical inputs.

| Result | Declaration |
| --- | --- |
| Green–Tao for subsets of positive relative density, with a narrow step | `Progressions.Named.green_tao` |
| Maynard–Tao for admissible tuples | `Progressions.Named.maynard_tao` |
| Infinitely many consecutive prime gaps of a fixed size at most 246 | `Progressions.Named.consecutive_prime_gaps` |

### Adapted proofs

[Samuel Schlesinger’s proof of Kneser’s addition theorem](TheoremPackages/Kneser/README.md) is available as `Kneser.addition` via `import Kneser`. The [classical Weyl estimate](TheoremPackages/WeylSums/NOTICE.md) uses the Formal Papers authors’ differencing proof. The cubic estimate with a linear twist adapts that argument.

## Checking a proof

With elan installed, run the following commands from the repository root to check the Vinogradov package.

```sh
cd TheoremPackages/Vinogradov
lake exe cache get
lake build
lake env lean Audit.lean
```

To use the result from another file in that project, write

```lean
import Vinogradov

#check Vinogradov.mean_value
#print axioms Vinogradov.mean_value
```

The [project build guide](BUILD.md) lists the verification commands for the full papers. The separately compiled packages preserve the original namespaces. Choose one copy of each source module in a given Lean environment.

## Scope and attribution

Comparing a formal statement with the paper also requires reading the definitions and hypotheses. Each paper’s README records the relevant qualifications.

The [Google DeepMind sources](GoogleDeepMind/SOURCES.txt) identify the three upstream paper formalizations, the revisions checked locally and their licenses. Other credits include [prime-gap, prime number theorem and sieve contributions](PrimeProgressions/Vendor/SOURCES.txt), [cslib-frontier](Combinatorics/NOTICE-CslibFrontier.md) and the project-specific notices in the upstream directories. Third-party code retains its own notices and licenses. The named-results file identifies which prime theorems are specializations and which results use imported work.

[SHA256SUMS](SHA256SUMS) gives checksums for this source snapshot.

