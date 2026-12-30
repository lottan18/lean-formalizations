# Sárközy’s theorem in $\mathbb{F}_q[t]$ via the van der Corput property

Steve Fan and Andrew Lott

[arXiv:2510.27581v3](https://arxiv.org/abs/2510.27581v3) · [PDF](https://arxiv.org/pdf/2510.27581v3) · [Paper license — CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)

Theorem 1 gives the lower bound over every finite field and the upper bound in characteristic different from two. The formalization retains both exponents.

## Formalization Notes

- **Section 10, Case 2.** The proof uses the cutoff from Case 1 and requires row $m$ to vanish at the later primes $P_{2m+1},\ldots,P_J$, beginning with the first row. The coefficient $(\log 2)/2$ of $N\log q/(q\log N)$ is unchanged.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1 | [Bridge.lean](../../FunctionFieldSarkozy/FunctionFieldSarkozy/Bridge.lean) | `theorem_1` |
| Upper bound and Hayes character estimate | [Bridge.lean](../../FunctionFieldSarkozy/FunctionFieldSarkozy/Bridge.lean) | `theorem_1_upper`, `grh` |
| Section 10, Case 1 | [Cutoff.lean](../../FunctionFieldSarkozy/FunctionFieldSarkozy/Cutoff.lean) | `theorem_1_lower_char_two` |
| Section 10, Case 2 | [Paired.lean](../../FunctionFieldSarkozy/FunctionFieldSarkozy/Paired.lean) | `paired_sequence`, `paired_large` |
| Section 10, lower bound | [TheoremOne.lean](../../FunctionFieldSarkozy/FunctionFieldSarkozy/TheoremOne.lean) | `theorem_1_lower` |

</details>

[Verification record](../../FunctionFieldSarkozy/Audit.txt) · [Google DeepMind’s PaperLib](https://github.com/google-deepmind/formal-papers/tree/dededb26c6db71b8847698487a26eecb6cfa095f) · [Build instructions](../../BUILD.md)
