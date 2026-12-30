# Power-saving density bounds for $K$-point configurations in $\mathbb{Z}^d$

Andrew Lott, Ákos Magyar and Nagendar Reddy Ponagandla

[arXiv:2609.13126v4](https://arxiv.org/abs/2609.13126v4) · [PDF](https://arxiv.org/pdf/2609.13126v4) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

For a nondegenerate lattice simplex with $K\geq 3$ vertices and $d\geq 4K+4$, the formalization proves Theorem 1.1, both corollaries and the density formulation. The proofs include the two background estimates used for the lattice counts.

## Formalization Notes

- **Sections 1 and 4.1.** The parameter $t$ is the ratio of squared distances. Lengths scale by $\sqrt t$. The similarity condition allows every $t>0$, and the count in Section 4.1 uses integral $t$.
- **Lemma 5.1.** Lean proves [Kitaoka’s lower bound](../../TheoremPackages/Kitaoka/README.md) for the fixed simplex in the dimension range of Theorem 1.1.
- **Appendix B.** The proof uses [Kim’s two-step flag mean](../../TheoremPackages/KimMeans/README.md). Evaluating the same integral in two orders determines the normalizing constants.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.1 | [Main.lean](../../Simplex/LottTheorems/Simplex/Main.lean) | `theorem_1_1` |
| Corollaries 1.2 and 1.3 | [Main.lean](../../Simplex/LottTheorems/Simplex/Main.lean) | `corollary_1_2`, `corollary_1_3` |
| Density formulation | [Main.lean](../../Simplex/LottTheorems/Simplex/Main.lean) | `density_threshold` |
| Section 5 and Lemma 5.1 | [Pointwise.lean](../../Simplex/LottTheorems/Simplex/Pointwise.lean) | `kitaokaLowerBound`, `simplex_count` |
| Section 8.4 | [MajorMoment.lean](../../Simplex/LottTheorems/Simplex/MajorMoment.lean) | `weighted_major_moment` |
| Section 9 | [ScaleInduction.lean](../../Simplex/LottTheorems/Simplex/ScaleInduction.lean) | `powerSaving_of_count_comparison` |
| Appendix B, Kim’s mean formulas | [KimMean.lean](../../Simplex/LottTheorems/Simplex/KimMean.lean) | `lattice_mean`, `flag_integral` |

</details>

[Verification record](../../Simplex/Verification.txt) · [Large sieve](../../Simplex/Upstream/LargeSieve/NOTICE.md) · [Weyl estimates](../../Simplex/Upstream/Weyl/NOTICE.md) · [Build instructions](../../BUILD.md)
