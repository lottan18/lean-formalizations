# On the van der Corput property for cubes

Steve Fan, Andrew Lott, Ákos Magyar, Máté Matolcsi and Imre Z. Ruzsa

[arXiv:2611.05267v2](https://arxiv.org/abs/2611.05267v2) · [PDF](https://arxiv.org/pdf/2611.05267v2) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Theorem 1.1 gives a nonnegative cosine polynomial supported on cube frequencies. Corollary 1.2 gives the bound $C_\varepsilon N^{59/60+\varepsilon}$ for sets with no nonzero cube difference.

## Formalization Notes

- **Theorem 1.1.** The polynomial is constructed on real representatives. Its frequencies are integers, so [periodicity](../../Cubes/CheckStatements.lean) gives the same function on the circle, with the stated normalization and bound.
- **Lemma 4.2.** For $\theta=a/q+\beta$ the rational coefficient is averaged over the least common multiple of $d$ and $q$. When $d$ divides $q$ this gives the displayed average over $q$ residues.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.1 | [CheckStatements.lean](../../Cubes/CheckStatements.lean) | `theorem_1_1` |
| Corollary 1.2 | [CheckStatements.lean](../../Cubes/CheckStatements.lean) | `corollary_1_2`, `cubeDifferenceFree_iff` |
| Lemma 4.1 | [ArithmeticMass.lean](../../Cubes/LottTheorems/Cubes/ArithmeticMass.lean) | `rankinMass_eulerProduct` |
| Lemma 4.3 | [MinorRamanujan.lean](../../Cubes/LottTheorems/Cubes/MinorRamanujan.lean) | `ramanujan_twist_eq_primitive_sum` |

</details>

[Verification record](../../Cubes/Verification.txt) · [Weyl estimates](../../Cubes/Upstream/Weyl/NOTICE.md) · [Build instructions](../../BUILD.md)
