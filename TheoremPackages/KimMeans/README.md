# Kim’s lattice and two-step flag means

The one-rank lattice count and the two-rank flag count on a fundamental domain of unimodular lattices with finite positive Haar measure. Existence in positive dimension is proved by `exists_domain`. The normalization uses two orders of unfolding. The line mean is the primitive rank-one case. See [the simplex application](https://arxiv.org/abs/2609.13126).

## Statements

| Import `KimMeans` | Original declaration |
| --- | --- |
| `KimMeans.lines` | `LottTheorems.Simplex.Kim.line_mean` |
| `KimMeans.lattices` | `LottTheorems.Simplex.Kim.lattice_mean` |
| `KimMeans.flags` | `LottTheorems.Simplex.Kim.flag_integral` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the Simplex project.
