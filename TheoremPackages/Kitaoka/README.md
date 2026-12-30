# Kitaoka’s representation bound for a fixed lattice simplex

Fix a nondegenerate lattice simplex with $K ≥ 3$ vertices in dimension $d ≥ 4K+4$. Let $G$ be the Gram matrix of the $K-1$ edge vectors from its first vertex. For every sufficiently large integer $n$, the number of integral matrices $X$ with $K-1$ rows and $d$ columns satisfying $XX^T = nG$ is at least $c n^{(K-1)(d-K)/2}$, where $c > 0$ depends only on the simplex and the dimension.

This is the fixed-simplex case of Kitaoka’s bound used in [§5 of the paper](https://arxiv.org/abs/2609.13126v4). [Pointwise.lean](LottTheorems/Simplex/Pointwise.lean) proves the [representation bound](LottTheorems/Simplex/CountLower.lean) for the [integral Gram equations](LottTheorems/Simplex/Representation.lean). Placing the resulting simplices in the box gives the unweighted count in Lemma 5.1.

## Statements

| Import `Kitaoka` | Original declaration |
| --- | --- |
| `Kitaoka.lower_bound` | `LottTheorems.Simplex.kitaokaLowerBound` |
| `Kitaoka.simplex_count` | `LottTheorems.Simplex.simplex_count` |

```lean
import Kitaoka

#check Kitaoka.lower_bound
#print axioms Kitaoka.lower_bound
```

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The [audit](Audit.lean) checks every declaration in 251 local modules, including 2,789 theorems. The [verification record](Audit.txt) gives both statements and their axiom dependencies.

## Sources and credits

The proofs come from the Simplex project. The [Farey arc definitions](PaperLib/NumberTheory/Analytic/FareyArcs/Defs.lean) come from the [Formal Papers Authors](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Analytic) under the [Apache 2.0 license](LICENSE-Weyl). OpenAI supplied the [additive large sieve](OAI/NumberTheory/Ostmann/Preliminaries/SeparatedAdditiveSieve.lean). See the [source and adaptations](NOTICE-LargeSieve.md) and [license](LICENSE-LargeSieve).
