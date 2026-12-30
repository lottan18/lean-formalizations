# Computations and observations on congruence covering systems

Raj Agrawal, Prarthana Bhatia, Kratik Gupta, Powers Lamb, Andrew Lott, Alex Rice and Christine Rose Ward

[arXiv:2208.09720v3](https://arxiv.org/abs/2208.09720v3) · [PDF](https://arxiv.org/pdf/2208.09720v3) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The formalization enumerates the covering systems in Table 1 up to affine equivalence. Proposition 1.2 gives the same minimum of eleven moduli for a distinct covering system with least modulus three.

## Formalization Notes

- **Table 1.** The counts agree through $k=8$. For $k=9$, Lean counts 253 sets and 605 classes, compared with 248 and 585 in the table. For $k=10$, the corresponding counts are 1,784 and 6,777, compared with 1,652 and 6,267.
- **Proposition 1.2.** The proof is independent of these counts.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Proposition 2.1 | [CoverBasic.lean](../../Combinatorics/Early/CoverBasic.lean) | `proposition_2_1` |
| Propositions 1.2 and 2.5 | [CoverMinimum.lean](../../Combinatorics/Early/CoverMinimum.lean) | `proposition_1_2`, `proposition_2_5` |
| Table 1, representatives | [CoverClassify.lean](../../Combinatorics/Early/CoverClassify.lean) | `classify` |
| Table 1, totals | [CoverTable.lean](../../Combinatorics/Early/CoverTable.lean) | `table_1` |
| Table 1, multiplicities and largest moduli | [CoverSummary.lean](../../Combinatorics/Early/CoverSummary.lean) | `summary_9`, `summary_10` |

</details>

[Verification record](../../Combinatorics/Audit.txt) · [Build instructions](../../BUILD.md)
