# Freiman’s 3k − 4 and 3k − 3 theorems

For finite sets of integers. If |A| = k ≥ 7 and |A + A| ≤ 3k − 3, then A is contained in an arithmetic progression of length at most 2k + 1 or is the disjoint union of two progressions with a common difference. The two real-number applications concern products of positive reals. See [the statements in §§2–3](https://arxiv.org/pdf/2307.06874). Kneser’s theorem is adapted from Samuel Schlesinger’s proof in cslib-frontier.

## Statements

| Import `Freiman` | Original declaration |
| --- | --- |
| `Freiman.three_k_minus_four` | `Early.SumProduct.theorem_2_1` |
| `Freiman.three_k_minus_three` | `Early.SumProduct.theorem_3_1` |
| `Freiman.products_two` | `Early.SumProduct.corollary_2_2` |
| `Freiman.products_three` | `Early.SumProduct.corollary_3_2` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the Combinatorics project.
