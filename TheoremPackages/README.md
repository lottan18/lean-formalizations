# Selected theorem packages

Each folder has its own Lake project and imports only the supporting modules it needs. See the package README for the exact scope, theorem names and build commands.

From this directory, use `sh check.sh Vinogradov` to check one package, or run `sh check.sh` for all ten. Each project selects its own Lean toolchain. The first build fetches mathlib and its cache. Building the Ramsey certificates can take some time.

| Import | Result | Local modules | Theorems audited |
| --- | --- | ---: | ---: |
| [Vinogradov](Vinogradov/README.md) | Mean value theorem | 36 | 312 |
| [WeylSums](WeylSums/README.md) | Monomial estimates and cubic sums with a linear twist | 67 | 933 |
| [Freiman](Freiman/README.md) | 3k − 4 and 3k − 3 | 50 | 818 |
| [Kneser](Kneser/README.md) | Addition theorem | 4 | 202 |
| [RamseyFour](RamseyFour/README.md) | Four-color triangle Ramsey number at most 62 | 73 | 1,484 |
| [KimMeans](KimMeans/README.md) | Lattice and flag means | 103 | 1,319 |
| [Kitaoka](Kitaoka/README.md) | Representation bound for a fixed lattice simplex | 251 | 2,789 |
| [FunctionFieldInverse](FunctionFieldInverse/README.md) | Inverse theorem for function-field Weyl sums | 82 | 743 |
| [PolynomialSzemeredi](PolynomialSzemeredi/README.md) | Polynomial recurrence and density theorems | 73 | 916 |
| [FiniteTransference](FiniteTransference/README.md) | Dense model and bounded multiaffine concatenation | 92 | 1,057 |

These counts include supporting lemmas. Some modules occur in more than one package. The counts cannot be added to get the number of distinct results.

## [Vinogradov’s mean value theorem](Vinogradov/README.md)

For each integer d ≥ 0 and each ε > 0, one constant works for all integers X ≥ 1 and s ≥ 0. The count is of ordered pairs of s-tuples in [1, X] with equal sums of jth powers for every j from 1 to d. The proof uses finite residue classes, two-center interpolation and the lower-degree iteration of Guo, Li, Yung and Zorin-Kranich. See [their argument](https://arxiv.org/abs/1912.09798) and [Wooley’s nested efficient congruencing](https://arxiv.org/abs/1708.01220).

## [Weyl estimates](WeylSums/README.md)

Monomial sums of degree k ≥ 3 with σ = 1/(k(k−1)) and σ = 2^(1−k). The cubic bound with σ = 1/4 allows a real linear term and a real cutoff. The classical estimate uses the Formal Papers authors’ differencing proof. See [credits and source revisions](WeylSums/NOTICE.md).

## [Freiman’s 3k − 4 and 3k − 3 theorems](Freiman/README.md)

For finite sets of integers. If |A| = k ≥ 7 and |A + A| ≤ 3k − 3, then A is contained in an arithmetic progression of length at most 2k + 1 or is the disjoint union of two progressions with a common difference. The two real-number applications concern products of positive reals. See [the statements in §§2–3](https://arxiv.org/pdf/2307.06874). Kneser’s theorem is adapted from Samuel Schlesinger’s proof in cslib-frontier.

## [Kneser’s addition theorem](Kneser/README.md)

Samuel Schlesinger’s proof for nonempty finite subsets of abelian groups, ported to Lean 4.33.1. Includes the stabilizer formulation and the finite-family inequality. The source revision and Apache 2.0 license are included.

## [Fettes–Kramer–Radziszowski bound](RamseyFour/README.md)

Every four-coloring of the edges of the complete graph on 62 vertices contains a monochromatic triangle. The proof includes the critical three-colorings, the local compatibility checks and Kramer’s global argument. The finite certificates are verified in the Lean kernel. See [Fettes, Kramer and Radziszowski](https://combinatorialpress.com/article/ars/Volume%20072/volume-72-paper-5.pdf) and the proof guide in Early/Ramsey62.lean.

## [Kim’s lattice and two-step flag means](KimMeans/README.md)

The one-rank lattice count and the two-rank flag count on a fundamental domain of unimodular lattices with finite positive Haar measure. Existence in positive dimension is proved by `exists_domain`. The normalization uses two orders of unfolding. The line mean is the primitive rank-one case. See [the simplex application](https://arxiv.org/abs/2609.13126).

## [Kitaoka’s representation bound for a fixed lattice simplex](Kitaoka/README.md)

For a fixed nondegenerate lattice simplex with $K ≥ 3$ vertices in dimension $d ≥ 4K+4$, let $G$ be its anchored Gram matrix. For all sufficiently large integers $n$, at least $c n^{(K-1)(d-K)/2}$ integral matrices $X$ satisfy $XX^T = nG$. This is the lower bound used in [Lemma 5.1](https://arxiv.org/abs/2609.13126v4).

## [Lê–Liu–Wooley inverse theorem](FunctionFieldInverse/README.md)

The normalized large-sum implication for maximal shadow exponents satisfying `StarMax`, including η = 0. The proof first obtains a fixed accuracy, then uses the ε-free estimate. This is the form of [Lê–Liu–Wooley, Theorem 3.1](https://arxiv.org/pdf/1311.0892#page=11) in WeylStatements.lean.

## [Bergelson–Leibman and Szemerédi](PolynomialSzemeredi/README.md)

Polynomial multiple recurrence for measure-preserving actions of the additive group of a countable commutative ring free of finite rank over ℤ on a standard Borel probability space. Finite consequences include polynomial van der Waerden, multidimensional polynomial Szemerédi in integer boxes and the ordinary arithmetic-progression theorem.

## [Dense model, Gowers–Cauchy–Schwarz and concatenation](FiniteTransference/README.md)

A dense model on a finite probability space with uniform measure, a local cube inequality, and the bounded multiaffine case of Kravitz–Kuca–Leng used for the narrow progression argument. The concatenation statement uses the variable and fixed boxes from the application, with M ≥ H^(2m+1). For each slope, the selected monomial has nonzero coefficient in every coordinate.
