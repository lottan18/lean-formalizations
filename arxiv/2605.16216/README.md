# Extensions of the Furstenberg–Sárközy theorem via the arithmetic level-$d$ inequality

Carlo Francisco E. Adajar, Rishika Agrawal, Mukul Rai Choudhuri, Chian Yeong Chuah, Steve Fan, Swaroop Hegde, Andrew Lott, Krishnamohan Nandakumar and Nagendar Reddy Ponagandla

[arXiv:2605.16216v2](https://arxiv.org/abs/2605.16216v2) · [PDF](https://arxiv.org/pdf/2605.16216v2) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Lean proves Theorem 1.1, Theorem A and Theorem B(i). The verification includes the finite-field Weil estimate and the beta sieve from Google DeepMind’s PaperLib.

## Formalization Notes

- **Lemma 9.1.** In the product following (9.7), the bound $j<p^\gamma$ suffices. For $\gamma>1$, each factor is at most $p^\gamma\leq p^{2(\gamma-1)}$. Squaring (7.1) gives the required estimate with a different implied constant.
- **Section 12.** When fewer primes are available than the prescribed sample size, the proof takes all of them.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.1 and Theorem B(i) | [RiceWeil.lean](../../GroupIntersective436/GroupIntersective/RiceWeil.lean) | `theorem_1_1`, `theorem_B_i` |
| Theorem A | [TheoremA.lean](../../GroupIntersective436/GroupIntersective/TheoremA.lean) | `theorem_A` |
| Lemma 5.4 | [Progression.lean](../../GroupIntersective436/GroupIntersective/Progression.lean) | `lemma_5_4` |
| Lemma 8.3 | [RiceMinor.lean](../../GroupIntersective436/GroupIntersective/RiceMinor.lean) | `lemma_8_3` |
| Lemma 9.1, exceptional primes | [ExceptionalRepair.lean](../../GroupIntersective436/GroupIntersective/ExceptionalRepair.lean) | `exceptional_product`, `lemma_9_1` |

</details>

The p-adic compactness argument in [Roots.lean](../../GroupIntersective436/GroupIntersective/Roots.lean) adapts Andrew Lott’s earlier Lean work.

[Verification record](../../GroupIntersective436/Audit.txt) · [PaperLib sources](../../GoogleDeepMind/Background/README.md) · [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) · [Earlier reduction](../../GroupIntersective/Audit.txt) · [Build instructions](../../BUILD.md)
