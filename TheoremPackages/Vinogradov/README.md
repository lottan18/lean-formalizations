# Vinogradov’s mean value theorem

For each integer d ≥ 0 and each ε > 0, one constant works for all integers X ≥ 1 and s ≥ 0. The count is of ordered pairs of s-tuples in [1, X] with equal sums of jth powers for every j from 1 to d. The proof uses finite residue classes, two-center interpolation and the lower-degree iteration of Guo, Li, Yung and Zorin-Kranich. See [their argument](https://arxiv.org/abs/1912.09798) and [Wooley’s nested efficient congruencing](https://arxiv.org/abs/1708.01220).

The resulting upper bound is

$$J_{s,d}(X) \le C(d,\varepsilon)\left(X^{s+\varepsilon}+X^{2s-d(d+1)/2+\varepsilon}\right).$$

The separate critical-moment theorem assumes d ≥ 2. The finite decoupling theorem uses a prime p > d ≥ 1.

## Statements

| Import `Vinogradov` | Original declaration |
| --- | --- |
| `Vinogradov.mean_value` | `OddPowers.VMVT.all_degrees` |
| `Vinogradov.critical` | `OddPowers.VMVT.critical` |
| `Vinogradov.decoupling` | `OddPowers.VMVT.critical_decoupling` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v OddPowers Vinogradov
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the OddPowers project.

[KernelReplay.txt](KernelReplay.txt) lists all 36 modules replayed after a fresh compilation. The audit file is separate.
