# Weyl estimates

For integer k ≥ 3 the monomial sum has the following bound when P, q ≥ 1 are integers, a and q are coprime, and |α − a/q| ≤ 1/q². Write e(x) = exp(2πix).

$$
\left|\sum_{n=1}^{P}e(\alpha n^k)\right|
\le C(k,\varepsilon) P^{1+\varepsilon}
\left(q^{-1}+P^{-1}+\frac{q}{P^k}\right)^{\sigma}.
$$

The constant is uniform in P, a, q and α. Both choices of σ are proved for every ε > 0.

| Import `WeylSums` | Conclusion |
| --- | --- |
| `WeylSums.modern` | σ = 1/(k(k−1)) |
| `WeylSums.differencing` | σ = 2^(1−k) |
| `WeylSums.cubic_linear` | k = 3, σ = 1/4, with any additional real linear term ξn |
| `WeylSums.cubic_real` | The same cubic estimate through ⌊Y⌋ with the bound evaluated at the real number Y ≥ 1 |

The [modern inequality](WeylSums.lean) follows from the [critical Vinogradov mean value theorem](OddPowers/VMVT.lean) in degree k − 1. [ModernAdmissible](OddPowers/ModernAdmissible.lean) takes the k(k−1)th root. This is the estimate in (2.22) of [the odd powers paper](https://arxiv.org/abs/2609.16595). The final denominator in (1.1) should be P^k in the notation above.

The classical estimate uses the Formal Papers authors’ differencing proof. The linear twist is obtained by modifying the same argument. [NOTICE.md](NOTICE.md) records the upstream authors, versions and changes to the sources. [LICENSE](LICENSE) accompanies those contributions.

## Verification

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.txt](Audit.txt) gives the complete theorem statements and the axiom check for the 67 imported project modules, including the copied dependencies.

