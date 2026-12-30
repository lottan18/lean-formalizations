# Named results in PrimeProgressions

[NamedResults.lean](NamedResults.lean) exposes 18 theorems in `Progressions.Named`. The statements below specify which versions the library proves. The recurrence and transference arguments are in this project. The prime applications also use the bundled contributions credited below.

## Build and import

Use the project's pinned Lean 4.33.1 toolchain. From this directory, build the `NamedResults` library and replay its module.

```sh
lake exe cache get
lake build NamedResults
lake env leanchecker -v NamedResults
```

Compiling `NamedResults.lean` checks the transitive axiom dependencies of all 18 statements. It fails if it finds anything outside `propext`, `Classical.choice` and `Quot.sound`. The last command replays the module in the kernel. The broader [project audit](Audit.lean) checks the original declarations and their proof dependencies.

A file in the same project can then use the results directly.

```lean
import NamedResults
open Progressions.Named

#check polynomial_szemeredi
#check polynomial_multiple_recurrence
#check dense_model
#check bounded_concatenation
#print axioms green_tao

example (B : ℕ) : ∃ x t : ℕ, B < x ∧ 0 < t ∧ ∀ j < 5, (x + j * t).Prime :=
  prime_progressions 5 B
```

For the underlying recurrence proofs alone, import `Progressions.PSZBox`. The other individual modules used below can also be imported by their dotted file names.

## Polynomial recurrence

| Declaration in `Progressions.Named` | Statement | Underlying proof |
| --- | --- | --- |
| `polynomial_van_der_waerden` | For any finite family of polynomials over a commutative ring with zero constant terms and any finite palette, there are finite sets of possible bases and steps, fixed before the colouring. Some base x and positive integer t make x and all x + P(t) the same colour. | [PSZ.Color.vdW](Progressions/PSZColor.lean) |
| `polynomial_multiple_recurrence` | A measure-preserving additive action on a standard Borel probability space has polynomial multiple recurrence in positive lower mean. The acting ring is countable, commutative and free of finite rank over ℤ. For a measurable E of positive measure the averages over n = 1,…,N of the measure of E intersected with all its inverse images under Pᵢ(n) are bounded below by a positive constant for all large N. | [PSZ.System.recurrence](Progressions/PSZStructure.lean) |
| `coefficient_grid` | For each finite list of coefficient arrays and positive density there is one finite digit grid on which every sufficiently dense set contains a translate of the prescribed array shifts. The shifts in columns 1,…,D use t,…,tᴰ for one positive t. | [PSZ.polynomial_grid](Progressions/BergelsonLeibman.lean) and [the grid definition](Progressions/Grid.lean) |
| `uniform_polynomial_count` | Theorem E of the lattice paper. If 0 ≤ g ≤ 1 on (ℤ/Nℤ)ᵈ and its mean is at least δ > 0, the average of the product of g at x + Pⱼ(Wy)/W over x and 1 ≤ y ≤ M has a positive lower bound. The bound and the threshold for M are uniform in all positive W and N. | [theorem_E](Progressions/BergelsonLeibman.lean) and [Varnavides averaging](Progressions/Recurrence.lean) |
| `polynomial_szemeredi` | Bergelson–Leibman in finite integer boxes for a finite family of integer vector polynomials in one variable vanishing at zero. If A ⊆ {0,…,N}ᵈ has at least δNᵈ points, then for all large N there is a coordinatewise positive x in A and a positive t ≤ M such that every x + Pⱼ(t) belongs to A. M depends only on the family and δ. | [PSZ.polynomial_szemeredi](Progressions/PSZBox.lean), with the zero polynomial adjoined |
| `multidimensional_szemeredi` | With the same density and step bounds, A contains x and every x + tv for a prescribed finite set V of integer vectors. | Linear specialization of `polynomial_szemeredi` |
| `szemeredi` | A subset of {1,…,N} of size at least δN contains a k-term arithmetic progression with positive difference bounded in terms of k and δ, for all sufficiently large N. | One-dimensional linear specialization |

The recurrence proof follows [Bergelson and Leibman](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/BergLeib.pdf), including colour focusing, the compact and weak mixing arguments, and maximal recurrent factors. The Lean proof uses bounded factor-measurable weights in the relative PET induction and Smith normal form for the finite-index splitting. The finite box theorem imposes no general-position or distinctness hypothesis.

## Transference and box norms

* **`dense_model`** transports [Model.theorem_D](Progressions/DenseModel.lean) by a bijection to any nonempty finite space with uniform measure. Given ε > 0, choose a natural number K and a tolerance η > 0 before the space or test family F. Tests are real and bounded by one in absolute value. Assume that the absolute correlation of ν − 1 with every product of at most K tests is at most η, including the empty product. Every 0 ≤ f ≤ ν then admits 0 ≤ g ≤ 1 with absolute correlation of f − g against each test at most ε. The proof uses separation and polynomial approximation.
* **`gowers_cauchy_schwarz`** is [GCS.gcs](Progressions/Gowers.lean) for real functions on a finite abelian group. The [cube](Progressions/Faces.lean) uses a common translation and two independent samples per coordinate. The absolute value of the mixed average raised to the number of vertices is bounded by the product of the absolute single-function averages.
* **`bounded_concatenation`** is the bounded multiaffine case proved in [BoundedSplit.narrow](Progressions/BoundedNarrow.lean), following [Kravitz, Kuca and Leng, Theorem 1.10 and Lemma 3.5](https://arxiv.org/pdf/2407.08636#page=7). For d,m,s positive, take s integer vector directions in m parameters. Each is nonzero, separately affine and has the same monomial support in every coordinate. Select a monomial with nonzero coefficient in every coordinate of each direction. The [eligibility and selection conditions](Progressions/Directions.lean) record these requirements and a coefficient bound V.

  For a real function bounded by one in absolute value on (ℤ/Nℤ)ᵈ, a lower bound a^(2^s) on the parameter average of the variable box powers at length M forces a positive lower bound on the fixed box power at length H. The fixed box repeats each selected coefficient vector t times. The repetition count is fixed before a. The implication holds for all sufficiently large H and M ≥ H^(2m+1), uniformly in N and V. See the [precise implication](Progressions/DetectionInput.lean). The full concatenation theorem and the same implication under only 3H ≤ M are outside this result.

## Progressions and gaps in the primes

The first three statements use density relative to the primes at most N. They are deductions from [Lott–Magyar–Petridis–Pintz, Theorem 1](https://arxiv.org/abs/2504.14424), formalized as [Progressions.Lattice.theorem_1](Progressions/PrimeLattice.lean). They use the paper's narrow-step conclusion.

| Declaration in `Progressions.Named` | Statement |
| --- | --- |
| `polynomial_progressions_in_primes` | One-dimensional narrow polynomial progressions. For integer polynomials vanishing at zero, every subset A of relative density at least δ > 0 contains x and all x + Pⱼ(t) with 0 < t < (log N)ᴸ, for all sufficiently large N. The exponent L is fixed before δ. |
| `green_tao` | The relative Green–Tao conclusion for k-term arithmetic progressions with the same narrow-step bound, by taking Pⱼ(t) = jt. |
| `prime_progressions` | For every k and B there are k primes in arithmetic progression with positive difference and first term above B. |

The next five results use the lower count (1.1) from [Lott–Ponagandla](https://arxiv.org/abs/2505.17375). The local proof of [Theorem B and the length-50 estimate](Maynard/Conclusions.lean) supplies the inputs.

| Declaration in `Progressions.Named` | Statement |
| --- | --- |
| `fixed_prime_shifts` | From the explicit hypothesis `Twins.Count H m ε`, select a fixed subset S of H of size m+1 with arbitrarily large all-prime translates. This is the intermediate implication. |
| `maynard_tao` | For every m and every sufficiently long admissible tuple H, such an S exists. Admissibility means the tuple misses at least one residue modulo every prime. |
| `prime_clusters` | For each m there is a fixed set of m+1 distinct shifts with arbitrarily large all-prime translates. |
| `bounded_prime_gaps` | Some fixed positive difference b ≤ 246 occurs for arbitrarily large pairs of primes. |
| `consecutive_prime_gaps` | Some fixed positive gap b ≤ 246 occurs infinitely often between consecutive primes. |

For the numerical bound, the proof uses the [Engelsma tuple](Progressions/TwinTuple.lean), the length-50 count and [finite selection](Progressions/Corollaries.lean). Passing to the next prime and applying finite pigeonhole again gives the consecutive version. The argument does not specify the gap b.

## Lean proof credits

The project builds on mathlib. [Vendor/SOURCES.txt](Vendor/SOURCES.txt) records the pinned upstream revisions and local modifications. The vendored Lean proofs retain their own notices and licences.

* [Axiom Math's PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477) supplies sieve results, admissible tuples of arbitrary size, and [PrimeGaps.existsEpsCert50](Vendor/PrimeGapsLib/PrimeGapsCert/Gap246/Witness.lean) for the numerical bound. [Maynard/Margin.lean](Maynard/Margin.lean) adapts their proof to retain a quantitative margin.
* [PNT.primeCounting](Vendor/PrimeGapsLib/PrimeGapsTheory/NumberTheory/PNT.lean), used for the lattice density, is Axiom Math's deduction from [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), organized by Alex Kontorovich and Terence Tao. See [the bundled citation](Vendor/PNT/CITATION.cff).
* [Jonas Whidden's Bombieri–Vinogradov in Lean](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac) supplies [BombieriVinogradov.bombieriVinogradov](Vendor/BV/Solution.lean). Its [statement](Vendor/BV/BombieriVinogradov/Definitions/Statement.lean) gives the prime-counting discrepancy estimate for every level θ < 1/2. See [the bundled citation](Vendor/BV/CITATION.cff).
