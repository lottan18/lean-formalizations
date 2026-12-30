# The Furstenberg–Sárközy theorem for sums of an even number of odd powers

Alexandros Kalogirou, Andrew Lott, Ákos Magyar and Akash Singha Roy

[arXiv:2609.16595v1](https://arxiv.org/abs/2609.16595v1) · [PDF](https://arxiv.org/pdf/2609.16595v1) · [Paper license — CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)

The formalization proves Theorems 1.1 and 1.2 for admissible Weyl exponents and supplies the classical and modern specializations. It includes the cubic and quintic bounds, the bound above degree five and the lower bounds.

## Formalization Notes

- **Equations (1.1) and (2.22).** The denominator in the term involving $q$ is $X^{1/k}$ in (1.1). The proof uses $X^k$, as in (2.22). For odd $k>5$ and even $0<s\leq k-1$, the exponent remains $1-s/(k^2(k-1))+\varepsilon$.
- **Estimate following Theorem 1.1.** The Weyl saving $1/(k(k-1))$ follows from the mean value estimate in degree $k-1$. The [proof of the mean value theorem](../../TheoremPackages/Vinogradov/README.md) follows Guo, Li, Yung and Zorin-Kranich.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.1 and the small degrees | [Main.lean](../../OddPowers/OddPowers/Main.lean) | `theorem_1_1`, `cubic`, `quintic` |
| Theorem 1.2 | [Mixed.lean](../../OddPowers/OddPowers/Mixed.lean) | `theorem_1_2` |
| Modern specializations | [Modern.lean](../../OddPowers/OddPowers/Modern.lean) | `theorem_1_1_modern`, `theorem_1_2_modern` |
| Degrees above five | [Modern.lean](../../OddPowers/OddPowers/Modern.lean) | `above_quintic` |
| Vinogradov’s mean value theorem | [Vinogradov.lean](../../OddPowers/OddPowers/Vinogradov.lean) | `all_degrees` |

</details>

The [Weyl estimates](../../TheoremPackages/WeylSums/NOTICE.md) include an adaptation of the Formal Papers differencing argument.

[Verification record](../../OddPowers/Audit.txt) · [Build instructions](../../BUILD.md)
