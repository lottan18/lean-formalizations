# The van der Corput property for sums of two squares

Steve Fan and Andrew Lott

[arXiv:2606.29185v2](https://arxiv.org/abs/2606.29185v2) · [PDF](https://arxiv.org/pdf/2606.29185v2) · [Paper license — CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)

Theorem 1.1 and Corollary 1.2 follow from the Fourier estimate in Theorem 3.2. The circle formulation uses the same weight, scale and exponents as the paper.

## Formalization Notes

- **Section 3.** Pairing $v$ with $-v$ gives a half weight at zero in the one-sided series. The factor of two cancels on normalization. The [truncation](../../TwoSquares/TwoSquares/Retention.lean) removes the zero frequency and frequencies above $N$ before normalization.
- **Section 5.** Lean applies one-dimensional Poisson summation successively in the Gaussian coordinate and the two compact directions. This gives the same zero-frequency term and final estimate as the three-dimensional formula.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.1 and Corollary 1.2 | [PaperResults.lean](../../TwoSquares/TwoSquares/PaperResults.lean) | `theorem_1_1`, `corollary_1_2` |
| Lemma 3.1 | [Normalization.lean](../../TwoSquares/TwoSquares/Normalization.lean) | `lemma_3_1` |
| Theorem 3.2 | [PaperResults.lean](../../TwoSquares/TwoSquares/PaperResults.lean) | `theorem_3_2`, `theorem_3_2_circle` |
| Section 5, Poisson summation | [AssemblyPaper.lean](../../TwoSquares/TwoSquares/AssemblyPaper.lean) | `unnormalized_poisson` |
| Lemma 5.1 | [MajorPaper.lean](../../TwoSquares/TwoSquares/MajorPaper.lean) | `lemma_5_1` |
| Proposition 5.2 | [PaperResults.lean](../../TwoSquares/TwoSquares/PaperResults.lean) | `proposition_5_2` |

</details>

[Verification record](../../TwoSquares/Audit.txt) · [Sources and adaptations](../../TwoSquares/UPSTREAM.md) · [Build instructions](../../BUILD.md)
