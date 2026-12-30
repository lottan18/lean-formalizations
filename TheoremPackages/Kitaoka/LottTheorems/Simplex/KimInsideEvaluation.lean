import LottTheorems.Simplex.KimInsideIntegral
import LottTheorems.Simplex.KimInsideRadial
import LottTheorems.Simplex.KimNormalizationFrameFlag

/-! The mean of the flags of ranks 1 and r at height one,
computed by choosing the rank-r lattice first. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
open Inside
variable {r s k : ℕ} {D : Set (RealSL (r+s))} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}
variable {hr : 0 < r} {hs : 0 < s} {c : ℝ≥0∞}

theorem lintegral_insideDensity (hr : 0 < r) (hs : 0 < s) (hk : k ≤ r)
    (D₂ : Set (RealSL s))
    (hq : ∀ H : ℝ, 0 ≤ H → quotientIntegral D₁ k H =
      haarMeasure r D₁ * ENNReal.ofReal (kimLatticeCoefficient r k * H^r)) :
    (∫⁻ α in Ioc (0:ℝ) 1, ENNReal.ofReal (α^(r+s-1)) *
      (quotientIntegral D₁ k (insideRadius k r 1 α) * haarMeasure s D₂)) =
    (haarMeasure r D₁ * haarMeasure s D₂) *
      ENNReal.ofReal (kimLatticeCoefficient r k * (1 / ((r+s-k:ℕ):ℝ))) := by
  have he := insideRadial hr hs hk (kimLatticeCoefficient_nonneg r k) zero_le_one zero_le_one
  simp only [one_pow,mul_one] at he
  have hm : Measurable (fun α : ℝ => ENNReal.ofReal (kimLatticeCoefficient r k *
      (α ^ (r+s-1) * insideRadius k r 1 α ^ r))) := by
    have := measurable_radius k r 1
    fun_prop
  rw [← he,← lintegral_const_mul _ hm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
  rw [hq _ (insideRadius_nonneg k r zero_le_one α),
    ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg r k),
    ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg r k),
    ENNReal.ofReal_mul (pow_nonneg hα.1.le (r+s-1))]
  exact (show ∀ a b c d e : ℝ≥0∞, a * (b * (c * d) * e) = (b * e) * (c * (a * d)) by
    intros; ac_rfl) _ _ _ _ _

theorem UpperEquation.inside_mean (h : UpperEquation hr hs c) (hl : LowerEquation hr hs c)
    (hd : MeasurableSet D) (td : KimDomain D)
    (h₁ : MeasurableSet D₁) (t₁ : KimDomain D₁) (h₂ : MeasurableSet D₂) (t₂ : KimDomain D₂)
    (hline : ∀ H : ℝ, 0 ≤ H → quotientIntegral D₁ 1 H =
      haarMeasure r D₁ * ENNReal.ofReal (kimLatticeCoefficient r 1 * H^r)) :
    (∫⁻ x in D, transportedFlagCount (inverseFrame x).toContinuousLinearMap 1 r 1 1
      ∂haarMeasure (r+s)) =
      quotientIntegral D r 1 * ENNReal.ofReal (((r+s:ℕ):ℝ) / ((r+s-1:ℕ):ℝ) *
        kimLatticeCoefficient r 1) := by
  rw [h.inside one_pos hr hd td h₁ t₁ h₂ t₂ 1 1,
    lintegral_insideDensity (k := 1) hr hs hr D₂ hline,← mul_assoc,← mul_assoc c,
    hl.density hd td h₁ t₁ h₂ t₂,mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end LottTheorems.Simplex.Kim
end
