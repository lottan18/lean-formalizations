# Refined upper bounds on Schur-like numbers

Swaroop Hegde, Andrew Lott, Giorgis Petridis and Nagendar Reddy Ponagandla

[arXiv:2608.03661v1](https://arxiv.org/abs/2608.03661v1) · [PDF](https://arxiv.org/pdf/2608.03661v1) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The formalization gives the strict product upper bound and the dyadic lower bound. The independent Lean project also includes the asymptotic estimates and the sharper product bound on page 5.

## Formalization Notes

- **Theorem 1.** The proof first gives a sufficient condition on the interval length. The declaration `S_lt_bound` passes to the least such length and retains the strict inequality.
- **Page 5.** The unnumbered refinement is recorded separately as `sharper_product`.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Section 1, dyadic lower bound | [Defs.lean](../../GoogleDeepMind/2608.03661/Papers/arxiv_2608_03661/Defs.lean) | `two_pow_le_schurLikeNumber` |
| Theorem 1 | [UpperBound.lean](../../GoogleDeepMind/2608.03661/Papers/arxiv_2608_03661/UpperBound.lean) | `hasMonoSchurLikeSolOn_of_schurLikeProd_le` |
| Section 1, strict upper bound | [UpperBound.lean](../../GoogleDeepMind/2608.03661/Papers/arxiv_2608_03661/UpperBound.lean) | `schurLikeNumber_lt_schurLikeProd` |
| Theorem 1, independent proof | [Main.lean](../../SchurLike/SchurLike/Main.lean) | `theorem_1`, `S_lt_bound` |
| Page 5, refined product estimate | [Refined.lean](../../SchurLike/SchurLike/Refined.lean) | `sharper_product` |

</details>

Google DeepMind supplied the [original formalization](../../GoogleDeepMind/2608.03661/formalization.yaml) under the [Apache 2.0 license](../../GoogleDeepMind/2608.03661/LICENSE). OpenAI Codex generated the local additions and notes. [Source revision](../../GoogleDeepMind/SOURCES.txt).

[Upstream audit](../../GoogleDeepMind/2608.03661/Audit.txt) · [Local verification](../../SchurLike/Audit.txt) · [Build instructions](../../BUILD.md)
