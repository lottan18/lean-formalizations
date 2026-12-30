import Squares.Polynomial
import Squares.LowerBound

/-!
# Connecting the lower-bound reduction to an actual square witness

Only the rate bound, the early atom bound, and the Harnack comparison remain
hypotheses of this theorem. The coefficient estimates are derived internally
from the actual nonnegative square cosine polynomial.
-/

noncomputable section
namespace Squares

theorem lower_bound_of_comparison {X : ℕ} {a₀ : ℝ} {a M : ℕ → ℝ}
    (hP : IsSquareWitness X a₀ a) (hX : 2 ≤ X) (K κ : ℝ) (hK : 0 < K)
    (hM : ∀ n ∈ Finset.Icc 1 X, 1 / Real.log (X : ℝ) ≤ M n)
    (hearly : Real.exp (-1) ≤ LowerBound.average (Finset.Icc 1 X) a M a₀ (1 / K))
    (hharnack : ((1 / K) / (2 * (Real.log (X : ℝ)) ^ 2)) ^ κ *
      LowerBound.average (Finset.Icc 1 X) a M a₀ (1 / K) ≤
      LowerBound.average (Finset.Icc 1 X) a M a₀ (2 * (Real.log (X : ℝ)) ^ 2)) :
    Real.exp (-1 - κ * Real.log (K * (2 * (Real.log (X : ℝ)) ^ 2))) / 2 ≤ a₀ := by
  apply LowerBound.conditional_lower_bound_from_average_comparison
    (Finset.Icc 1 X) a M a₀ (X : ℝ) K κ (witness_constant_nonneg hP)
    (by exact_mod_cast hX) hK
  · simp
  · exact fun n hn => witness_coefficient_bound hP hn
  · exact hM
  · exact hearly
  · exact hharnack

end Squares
