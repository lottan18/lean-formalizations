# Additive large sieve

The Lean source in this package is from OpenAI's `openai/math` project, released under the Apache License, Version 2.0. The original toolchain was Lean 4.34.1. This package pins Lean and mathlib 4.33.1. The complete upstream revision is [0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann).

`OAI.Ostmann.separated_additive_sieve` bounds the squared finite Fourier samples at δ-separated points on the circle by `(M + 1/δ)` times the squared coefficient norm. For length M, the first frequency in the theorem can be chosen through the shift J.

The single source file concatenates the 18 upstream modules needed for this theorem in dependency order. Each section is labelled with its original module path. The public import path and theorem name agree with the upstream package. For mathlib 4.33.1 the proof of the Hermitian eigenvector identity uses the adjoint matrix identity explicitly, and a conditional simplification uses the name `if_neg`. The original license is included in [LICENSE-LargeSieve](LICENSE-LargeSieve).
