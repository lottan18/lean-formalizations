# The pigeonhole principle and multicolor Ramsey numbers

Vishal Balaji, Powers Lamb, Andrew Lott, Dhruv Patel, Alex Rice, Sakshi Singh and Christine Rose Ward

[arXiv:2108.08410v2](https://arxiv.org/abs/2108.08410v2) · [PDF](https://arxiv.org/pdf/2108.08410v2) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Theorem 1.3 gives the multicolor Ramsey bounds. The numerical specialization of Corollary 7.2 uses $d=66-R_4(3)$ and the bound $d\geq 4$.

## Formalization Notes

- **Corollary 7.2.** The proof uses $R_4(3)\leq 62$, due to Fettes, Kramer and Radziszowski. Lean verifies the certificates for the critical three-colorings and then applies the four-color argument.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.3 and Example 2.7 | [RamseyResults.lean](../../Combinatorics/Early/RamseyResults.lean) | `theorem_1_3`, `example_2_7` |
| Theorem 3.3 and Corollary 3.5 | [RamseyMainBound.lean](../../Combinatorics/Early/RamseyMainBound.lean) | `theorem_3_3`, `corollary_3_5` |
| Theorem 3.8 and Corollary 3.9 | [RamseyAsymptotic.lean](../../Combinatorics/Early/RamseyAsymptotic.lean) | `theorem_3_8`, `corollary_3_9` |
| Corollary 7.2 | [Ramsey62.lean](../../Combinatorics/Early/Ramsey62.lean) | `ramsey62`, `corollary_7_2_explicit` |

</details>

[Verification record](../../Combinatorics/Audit.txt) · [Build instructions](../../BUILD.md)
