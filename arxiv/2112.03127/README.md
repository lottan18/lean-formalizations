# Schur’s theorem in integer lattices

Vishal Balaji, Andrew Lott and Alex Rice

[arXiv:2112.03127v4](https://arxiv.org/abs/2112.03127v4) · [PDF](https://arxiv.org/pdf/2112.03127v4) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The formalization covers the Ramsey bound in Theorem 1.5 and the computation $S^*_2(3,3)=18$. A second proof of Theorem 1.5 is included in the Combinatorics project.

## Formalization Notes

- **Theorem 1.4.** The one-dimensional argument applies for $k\geq 2$. For $k=1$ the equation reduces to $0=x_1$, since the sum on the left is empty. The [formalization](../../GoogleDeepMind/2112.03127/Papers/arxiv_2112_03127/OneDimBounds.lean) treats this endpoint separately.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.4, $k\geq 2$ | [OneDimBounds.lean](../../GoogleDeepMind/2112.03127/Papers/arxiv_2112_03127/OneDimBounds.lean) | `exists_mono_schur_icc_of_ramsey_sub_one_le` |
| Theorem 1.5 | [MainTheorem.lean](../../GoogleDeepMind/2112.03127/Papers/arxiv_2112_03127/MainTheorem.lean) | `maxModifiedSchurNumber_le_ramsey_pow_sub_one` |
| Section 4, three colors | [ThreeColors.lean](../../GoogleDeepMind/2112.03127/Papers/arxiv_2112_03127/ThreeColors.lean) | `maxModifiedSchurNumber_two_three_three` |
| Theorem 1.5, independent proof | [SchurLattice.lean](../../Combinatorics/Early/SchurLattice.lean) | `theorem_1_5` |

</details>

Google DeepMind supplied the [original formalization](../../GoogleDeepMind/2112.03127/formalization.yaml) under the [Apache 2.0 license](../../GoogleDeepMind/2112.03127/LICENSE). OpenAI Codex generated the local additions and notes. [Source revision](../../GoogleDeepMind/SOURCES.txt).

[Upstream audit](../../GoogleDeepMind/2112.03127/Audit.txt) · [Independent verification](../../Combinatorics/Audit.txt) · [Build instructions](../../BUILD.md)
