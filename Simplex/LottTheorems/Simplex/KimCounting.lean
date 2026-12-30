import LottTheorems.Simplex.MatrixBridge
import SimplexDensity.KimHaarModel
import SimplexDensity.UnimodularSpace
import SimplexDensity.PrimitiveFlagOrbit

/-! Appendix B. Combine the saturated row-lattice decomposition, complementary
determinant identity, packing estimate, fixed-lattice transfer and dyadic sums
from the earlier development with the v4 finite matrix count. Only the
two-step means in the ranks actually used by the moment are required. -/
namespace LottTheorems.Simplex
open MeasureTheory SimplexDensity.LatticeCount SimplexDensity.UnimodularSpace
open scoped ENNReal
noncomputable section

theorem matrix_count_of_lattice_estimates {s t n : ℕ}
    (E : MatrixLatticeEstimates n s t) (hn : s+t < n)
    (hs : 2*s ≤ n) (ht : 2*t ≤ n) :
    ∃ C > (0:ℝ), ∀ R : ℕ, 1 ≤ R →
      ((orthogonalMatrixPairs s t n R).card : ℝ) ≤ C*(R:ℝ)^(n*(s+t)-2*s*t) := by
  simpa only [matrixPair_card] using matrix_orthogonality_of_lattice_estimates E hn hs ht

/-- The unnormalized two-height integral needed in dimension n. This is
an explicit condition on Haar measure, not an extra axiom. -/
def FlagIntegral (n : ℕ) (D : Set (RealSL n)) : Prop :=
  ∀ r b : ℕ, 0 < r → r < b → b < n → ∀ H₁ H₂ : ℝ, 0 ≤ H₁ → 0 ≤ H₂ →
    (∫⁻ x in D, transportedFlagCount (inverseFrame x).toContinuousLinearMap r b H₁ H₂
      ∂haarMeasure n) = haarMeasure n D *
      ENNReal.ofReal (kimTwoFlagCoefficient n r b * H₁ ^ b * H₂ ^ (n-r))

/-- Use the concrete determinant-one frames on SL(n,ℝ), normalized on D. -/
def kimModelFromIntegral {n : ℕ} (D : Set (RealSL n))
    (h₀ : haarMeasure n D ≠ 0) (hfin : haarMeasure n D ≠ ∞) (hI : FlagIntegral n D) :
    KimMeanModel n where
  Space := RealSL n
  measurableSpace := inferInstance
  measure := normalizedDomainMeasure (haarMeasure n) D
  probability := normalizedDomainMeasure_probability _ _ h₀ hfin
  frame := inverseFrame
  frame_det_one := inverseFrame_det_one
  frame_norm_measurable := inverseFrame_norm_measurable
  mean := by
    intro r b hr hrb hb H₁ H₂ h₁ h₂
    rw [lintegral_normalizedDomainMeasure, hI r b hr hrb hb H₁ H₂ h₁ h₂,
      ← mul_assoc, ENNReal.inv_mul_cancel h₀ hfin, one_mul]

/-- B.1 with no hypothesis on a positive-rank block or on a row count. -/
theorem matrix_count_of_kim {s t n : ℕ} (model : KimMeanModel n)
    (hn : s + t < n) (hs : 2*s ≤ n) (ht : 2*t ≤ n) :
    ∃ C > (0:ℝ), ∀ R : ℕ, 1 ≤ R →
      ((orthogonalMatrixPairs s t n R).card : ℝ) ≤ C*(R:ℝ)^(n*(s+t)-2*s*t) := by
  obtain ⟨E⟩ := model.matrixLatticeEstimates hn
  exact matrix_count_of_lattice_estimates E hn hs ht

/-- The exact exponent and dimensions used in the balanced cut moment. -/
theorem balanced_count_of_kim {K : ℕ} (model : KimMeanModel (K+1)) :
    ∃ C > (0:ℝ), ∀ P : ℕ, 1 ≤ P →
      ((orthogonalMatrixPairs (K/2) (K-K/2) (K+1) P).card : ℝ) ≤
        C*(P:ℝ)^((K+1)*K-2*(K/2)*(K-K/2)) := by
  have he : K/2 + (K-K/2) = K := by omega
  simpa only [he] using matrix_count_of_kim (s := K/2) (t := K-K/2) model
    (by omega) (by omega) (by omega)
end
end LottTheorems.Simplex
