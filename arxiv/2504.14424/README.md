# Polynomial configurations in dense subsets of the prime lattice

Andrew Lott, Ákos Magyar, Giorgis Petridis and János Pintz

[arXiv:2504.14424v1](https://arxiv.org/abs/2504.14424v1) · [PDF](https://arxiv.org/pdf/2504.14424v1) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The statement of Theorem 1 is unchanged. The common parameter satisfies $0<y<(\log X)^L$, where $L$ depends only on the fixed data and is chosen before the density.

## Formalization Notes

- **Proposition 2.1.** The exponential moment estimate follows the argument of [Lott–Ponagandla, §6](https://arxiv.org/html/2505.17375v2#S6).
- **Proposition 3.1.** The induction hypothesis is strengthened to retain the distinguished node, and the choice of the nonlinear node is specified.
- **Equation (3.26).** The averaging scales are separated to account for endpoint errors.
- **Proposition 4.1.** For the directions arising in Section 3, Lean proves the required special case of the [Kravitz–Kuca–Leng](https://arxiv.org/abs/2407.08636) concatenation theorem directly. This avoids the uniformity issue after (4.10).
- **Section 5.** The polynomial rescaling and the uniformity required in the $W$-trick are made explicit.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1 | [PrimeLattice.lean](../../PrimeProgressions/Progressions/PrimeLattice.lean) | `theorem_1` |
| Proposition 2.1, exponential moment | [BadPrimeMoment.lean](../../PrimeProgressions/Progressions/BadPrimeMoment.lean) | `moment_of_coeff` |
| Polynomial forms estimate | [PrimeLattice.lean](../../PrimeProgressions/Progressions/PrimeLattice.lean) | `polynomial_forms` |
| Proposition 3.1, PET induction | [PaperWeight.lean](../../PrimeProgressions/Progressions/PaperWeight.lean) | `paper_schedule_and_checked` |
| Equation (3.26) | [Endpoints.lean](../../PrimeProgressions/Progressions/Endpoints.lean) | `sample_shift` |
| Corollary 3.1 with separated scales | [PrimeLattice.lean](../../PrimeProgressions/Progressions/PrimeLattice.lean) | `von_neumann` |
| Terminal directions from Section 3 | [Repair.lean](../../PrimeProgressions/Progressions/Repair.lean) | `proposition_4_1` |
| Bounded concatenation | [BoundedNarrow.lean](../../PrimeProgressions/Progressions/BoundedNarrow.lean) | `narrow` |
| Theorem E | [BergelsonLeibman.lean](../../PrimeProgressions/Progressions/BergelsonLeibman.lean) | `theorem_E` |
| Section 5, polynomial rescaling | [Lift.lean](../../PrimeProgressions/Progressions/Lift.lean) | `rescale_spec` |

</details>

[Verification record](../../PrimeProgressions/Audit.txt) · [Sources and credits](../../PrimeProgressions/Vendor/SOURCES.txt) · [Build instructions](../../BUILD.md)
