# The sum-product problem for small sets

Ginny Ray Clevenger, Haley Havard, Patch Heard, Andrew Lott, Alex Rice and Brittany Wilson

[arXiv:2307.06874v2](https://arxiv.org/abs/2307.06874v2) · [PDF](https://arxiv.org/pdf/2307.06874v2) · [Paper license — arXiv non-exclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)

Theorem 1.1 gives the values of $SP(k)$ for $2\leq k\leq 9$. Both arguments for $4\leq k\leq 7$ are included. The qualifications below concern the auxiliary statements about geometric progressions.

## Formalization Notes

- **Lemma 2.4.** For signed ratios the exclusions include both $-2$ and its reciprocal $-1/2$, since $1-1/2=1/4+1/4$.
- **Theorem 3.3.** The even case begins at $k=4$. Two distinct terms give three sums.
- **Lemma 3.5.** In part (ii), each of the pairs $(r,z)=(-3,7/3)$ and $(-3/2,1/6)$ admits two solutions. In part (iii) the proof excludes $z=-r^n$. The [signed cases](../../Combinatorics/Early/SumProductSigned.lean) are treated separately. The values in Theorem 1.1 for positive integers are unchanged.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.1 and Corollaries 2.5 and 3.4 | [SumProductTable.lean](../../Combinatorics/Early/SumProductTable.lean) | `theorem_1_1`, `corollary_2_5_lower`, `corollary_3_4` |
| Theorems 2.1 and 3.1 | [SumIndexThree.lean](../../Combinatorics/Early/SumIndexThree.lean) | `theorem_2_1`, `theorem_3_1` |
| Corollary 2.2 | [SumRealInverse.lean](../../Combinatorics/Early/SumRealInverse.lean) | `corollary_2_2` |
| Corollary 3.2 | [SumRealThree.lean](../../Combinatorics/Early/SumRealThree.lean) | `corollary_3_2` |
| Lemma 2.4 | [SumProductSignedSidon.lean](../../Combinatorics/Early/SumProductSignedSidon.lean) | `lemma_2_4` |
| Theorem 3.3 and Lemma 3.5 | [SumProductExceptions.lean](../../Combinatorics/Early/SumProductExceptions.lean) | `even_two_example`, `extra_minus_three`, `extra_minus_three_halves`, `negative_orbit_example` |

</details>

The proof uses [Samuel Schlesinger’s formalization of Kneser’s theorem](../../Combinatorics/NOTICE-CslibFrontier.md).

[Verification record](../../Combinatorics/Audit.txt) · [Build instructions](../../BUILD.md)
