# Bourgain’s $L^2$ pointwise ergodic theorem over function fields

Thái Hoàng Lê and Andrew Lott

[arXiv:2605.28997v1](https://arxiv.org/abs/2605.28997v1) · [PDF](https://arxiv.org/pdf/2605.28997v1) · [Paper license — arXiv non-exclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)

Lean proves all four conclusions of Theorem 2, Theorems 3–7 and the appendix estimates. The numbering follows arXiv v1. Theorem 1 recalls Bourgain’s result over the integers.

## Formalization Notes

- **Corollary C.3.** For exponent one, the proof repeats a complete period and applies the linear Gauss sum estimate.
- **Inverse theorem.** The two applications require only a fixed accuracy. The proof chooses the moment order after fixing this accuracy and then applies the $\varepsilon$-free estimate. It does not require the full sharp range of the Kuo–Liu–Zhao moment bound.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 2 | [Arxiv.lean](../../FunctionFieldBourgain/FunctionFieldBourgain/Arxiv.lean) | `theorem_2` |
| Theorems 3–5 | [Arxiv.lean](../../FunctionFieldBourgain/FunctionFieldBourgain/Arxiv.lean) | `theorem_3`, `theorem_4`, `theorem_5` |
| Theorems 6 and 7 and Corollary C.1 | [Weyl.lean](../../FunctionFieldBourgain/FunctionFieldBourgain/Weyl.lean) | `theorem_6`, `theorem_7`, `corollary_C_1` |
| Proposition B.1 and Corollaries C.2 and C.3 | [Corollaries.lean](../../FunctionFieldBourgain/FunctionFieldBourgain/Corollaries.lean) | `proposition_B_1`, `corollary_C_2`, `corollary_C_3` |
| Lê–Liu–Wooley inverse theorem | [Inverse.lean](../../FunctionFieldBourgain/FunctionFieldBourgain/Inverse.lean) | `llw` |

</details>

[Verification record](../../FunctionFieldBourgain/Audit.txt) · [Build instructions](../../BUILD.md)
