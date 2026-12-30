import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic for balanced cuts and the appendix matrix count

The rank-maximization result is an algebraic component of the matrix
orthogonality count. It does not assert that counting estimate itself.
-/

namespace SimplexDensity

/-- A balanced cut has both parts of size at most half of `K + 1`. -/
theorem balanced_cut_dimension {K s t : ℕ}
    (hsize : s + t = K) (hst : s ≤ t + 1) (hts : t ≤ s + 1) :
    2 * max s t ≤ K + 1 := by
  omega

/-- The auxiliary matrix has more columns than the total cut size. -/
theorem cut_dimension_strict {K s t : ℕ} (hsize : s + t = K) :
    s + t < K + 1 := by omega

/-- The two geometric-series exponents in the appendix are strictly positive. -/
theorem flag_sum_exponents_positive {n s t r u : ℤ}
    (hn : s + t < n) (hr : r ≤ s) (hu : u ≤ t) :
    0 < (n - u) - s ∧ 0 < n - r - t := by omega

/-- The exponent for rank pair `(r,u)` in the orthogonality count. -/
def orthogonalityRankExponent (n r u : ℤ) : ℤ := n * (r + u) - 2 * r * u

/-- In the stated dimension range, the largest rank gives the largest exponent. -/
theorem orthogonality_rank_exponent_le {n s t r u : ℤ}
    (hr : r ≤ s) (hu : u ≤ t) (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) :
    orthogonalityRankExponent n r u ≤ orthogonalityRankExponent n s t := by
  have h₁ : 0 ≤ (s - r) * (n - 2 * u) :=
    mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ (t - u) * (n - 2 * s) :=
    mul_nonneg (by omega) (by omega)
  unfold orthogonalityRankExponent
  nlinarith

/-- Rewriting the appendix's flag-rank expression in terms of the two row ranks. -/
theorem flag_exponent_eq (n r d₂ : ℤ) :
    n ^ 2 - n * (r + d₂) + 2 * r * d₂ =
      orthogonalityRankExponent n r (n - d₂) := by
  unfold orthogonalityRankExponent
  ring

end SimplexDensity
