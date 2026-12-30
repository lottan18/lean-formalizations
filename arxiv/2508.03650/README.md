# Notes and computations on forbidden differences

Christian Dean, Haley Havard, Elizabeth Hawkins, Patch Heard, Andrew Lott and Alex Rice

[arXiv:2508.03650v1](https://arxiv.org/abs/2508.03650v1) · [PDF](https://arxiv.org/pdf/2508.03650v1) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

**Partially complete.** Lean verifies the square-difference values in Table 1 through $N=224$, all lower bounds through $N=300$ and all of Table 2. I will complete the remaining upper bounds when more time and computing resources are available.

## Formalization Notes

- **Definition 2.2.** The congruence characterization uses a nonzero element of the forbidden set. For the singleton $\{0\}$, the congruence alone follows from the pigeonhole principle.
- **Theorem 3.2.** The strict bound holds for $N\geq 2$. At $N=1$ the extremal value is 1.
- **Section 4, Table 1.** Google DeepMind verified the first 72 entries. The additional certificates use the same graph. [Eight upper bounds](../../GoogleDeepMind/2508.03650/TABLE.md#outstanding-lean-checks) remain open in Lean. The [table](../../GoogleDeepMind/2508.03650/Table1.csv) gives the current bounds for all 300 entries.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.2 | [PrimeFormula.lean](../../GoogleDeepMind/2508.03650/Papers/arxiv_2508_03650/PrimeFormula.lean) | `forbidDiffMax_primeSet` |
| Theorem 1.3 | [SquareShiftOne.lean](../../GoogleDeepMind/2508.03650/Papers/arxiv_2508_03650/SquareShiftOne.lean) | `forbidDiffMax_posSquareSet_add_one` |
| Theorem 2.1 | [RuzsaMeasure.lean](../../GoogleDeepMind/2508.03650/Papers/arxiv_2508_03650/RuzsaMeasure.lean) | `tendsto_forbidDiffMax_div`, `exists_natDiffFree_upperNaturalDensity_eq` |
| Theorem 3.2 for $N\geq 2$ | [SquareShiftTwo.lean](../../GoogleDeepMind/2508.03650/Papers/arxiv_2508_03650/SquareShiftTwo.lean) | `ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two` |
| Theorem 3.2, endpoint and independent proof | [ShiftedTwo.lean](../../Combinatorics/Early/ShiftedTwo.lean) | `first_exception`, `strict_3_2` |
| Section 4, Table 1, local extension | [LottTable.lean](../../GoogleDeepMind/2508.03650/LottTable.lean) | `exact_prefix`, `lower`, `complete_iff` |
| Section 4, Table 2 | [CliqueCascade.lean](../../GoogleDeepMind/2508.03650/Papers/arxiv_2508_03650/CliqueCascade.lean) | `forbidDiffMax_primeSubOne_eq_table2PrimeSubOneValue` |

</details>

Google DeepMind supplied the [original formalization](../../GoogleDeepMind/2508.03650/formalization.yaml) under the [Apache 2.0 license](../../GoogleDeepMind/2508.03650/LICENSE). OpenAI Codex generated the local additions and notes. [Source revision](../../GoogleDeepMind/SOURCES.txt).

[Upstream audit](../../GoogleDeepMind/2508.03650/Audit.txt) · [Local verification](../../GoogleDeepMind/2508.03650/TableAudit.txt) · [Other results](../../Combinatorics/Audit.txt) · [Build instructions](../../BUILD.md)
