# The optimal van der Corput property for squares

Steve Fan and Andrew Lott

[arXiv:2610.07765v3](https://arxiv.org/abs/2610.07765v3) · [PDF](https://arxiv.org/pdf/2610.07765v3) · [Paper license — CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Theorems 1.1 and 1.3 give the upper and lower bounds for the constant coefficient of a nonnegative cosine polynomial with square frequencies, normalized to equal one at the origin. The coefficients of the nonconstant terms may have either sign. Corollary 1.2 gives the corresponding bound for sets with no nonzero square difference.

## Formalization Notes

- **Section 6.** The completion estimate uses the first $\omega(q)$ primes.
- **Section 9, Theorem 1.3.** The proof uses the compound Poisson construction. Where v3 invokes Herron’s inequality, Lean follows the authors’ earlier sector argument and derives the disk estimate from Schwarz’s lemma.
- **Appendix A, Corollary 1.2.** The [finite Fourier argument](../../Squares/squares_lean/Squares/Corollary.lean) uses $2N+1$ in place of $2N$. Both moduli separate the relevant differences and give the same asymptotic bound.

<details>
<summary>Lean declarations</summary>

| Paper | Lean source | Declarations |
| --- | --- | --- |
| Theorem 1.1 | [PaperStatements.lean](../../Squares/PaperStatements.lean) | `signedUpper` |
| Corollary 1.2 | [PaperStatements.lean](../../Squares/PaperStatements.lean) | `noSquareDifference` |
| Theorem 1.3 | [PaperStatements.lean](../../Squares/PaperStatements.lean) | `signedLower` |
| Section 6, completion estimate | [ManuscriptTail.lean](../../Squares/ManuscriptTail.lean) | `eventually_divisor_completion` |
| Section 8, upper bound | [ManuscriptTail.lean](../../Squares/ManuscriptTail.lean) | `upperBoundClaim_by_prime_count` |
| Appendix A, finite Fourier estimate | [Corollary.lean](../../Squares/squares_lean/Squares/Corollary.lean) | `square_free_cardinality_bound` |
| Section 9, Harnack comparison in Lean | [Harnack.lean](../../Squares/squares_lean/Squares/Harnack.lean) | `disk_harnack` |

</details>

[Verification record](../../Squares/audit.log) · [Archived checks](../../Squares/squares_lean/verification.json) · [Final estimates](../../Squares/manuscript-tail-audit.log) · [Build instructions](../../BUILD.md)
