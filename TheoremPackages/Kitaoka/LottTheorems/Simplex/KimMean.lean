import LottTheorems.Simplex.KimRankInduction
import LottTheorems.Simplex.KimNormalizationFrameMean
import LottTheorems.Simplex.CountInput

/-! Kim's mean formula for the rational flags used in Appendix B.
The invariant measure is normalized on a fundamental domain of SL(n,ℤ).
We use the two orders of unfolding to normalize the one-step means. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {n b : ℕ}

theorem lattice_mean (hb : 0 < b) (hn : b < n) (D : Domain n) (H : ℝ) (hH : 0 ≤ H) :
    quotientIntegral D.set b H =
      haarMeasure n D.set * ENNReal.ofReal (kimLatticeCoefficient n b * H^n) :=
  mean_induction (fun h U => line_mean h U) hb hn D H hH

theorem flag_integral (D : Domain n) : FlagIntegral n D.set :=
  flag_of_mean (fun hj hm U => lattice_mean hj hm U) D

theorem model_nonempty (hn : 0 < n) : Nonempty (KimMeanModel n) := by
  obtain ⟨D⟩ := exists_domain hn
  exact ⟨kimModelFromIntegral D.set D.positive.ne' D.finite (flag_integral D)⟩

end LottTheorems.Simplex.Kim

namespace LottTheorems.Simplex

/-- The two height cutoffs in Appendix B come from Kim's two-step mean. -/
theorem kim_balanced_matrix_bound (K : ℕ) : BalancedMatrixBound K := by
  obtain ⟨model⟩ := Kim.model_nonempty (Nat.succ_pos K)
  exact balancedMatrixBound_of_kim model

end LottTheorems.Simplex
end
