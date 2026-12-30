# Polynomial progressions in the generalized twin primes

Andrew Lott and Nagendar Reddy Ponagandla

[arXiv:2505.17375v2](https://arxiv.org/abs/2505.17375v2) · [PDF](https://arxiv.org/pdf/2505.17375v2) · [Paper license — CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/)

Theorem 1 and Corollary 1.1 give the polynomial progression statements for generalized twin primes. In Corollary 1.2 one positive gap of at most 246 is fixed before the polynomial family is chosen.

## Formalization Notes

- **Section 4.** The residue class is chosen so that each translate by an element of the tuple is coprime to $W$. If the tuple omits zero, the representative itself need not be coprime to $W$.
- **Section 6.** An exceptional prime may occur for several pairs. The sum over pairs bounds the contribution of the union from above.
- **Section 7.** The proof uses the same bounded concatenation argument as in the prime lattice paper. The bound of 246 uses the length-50 certificate and the sieve estimates.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1 and Theorem B | [Conclusions.lean](../../PrimeProgressions/Maynard/Conclusions.lean) | `generalized_twins`, `theorem_B` |
| Corollary 1.1 | [TwinRelative.lean](../../PrimeProgressions/Progressions/TwinRelative.lean) | `conclusions` |
| Corollary 1.2 | [Conclusions.lean](../../PrimeProgressions/Maynard/Conclusions.lean) | `gap_246` |
| Section 4 | [WTrick.lean](../../PrimeProgressions/Progressions/WTrick.lean) | `w_trick` |
| Section 5, sieve weights | [TwinMain.lean](../../PrimeProgressions/Progressions/TwinMain.lean) | `main_all` |
| Polynomial forms estimate | [TwinSieve.lean](../../PrimeProgressions/Progressions/TwinSieve.lean) | `tuple_forms` |
| Section 6, dyadic ranges | [TwinDyadic.lean](../../PrimeProgressions/Progressions/TwinDyadic.lean) | `good_average_dyadic` |

</details>

[Verification record](../../PrimeProgressions/Audit.txt) · [Sieve estimates and certificates](../../PrimeProgressions/NAMED_RESULTS.md#lean-proof-credits) · [Sources and credits](../../PrimeProgressions/Vendor/SOURCES.txt) · [Build instructions](../../BUILD.md)
