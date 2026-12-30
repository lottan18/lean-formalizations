import LottTheorems.Simplex.KimNormalizationFrameSingle

/-! # The one-step density
The radial measure is α^(n−1) dα. Its integral up to H determines
the common constant in the two orders of summation. -/

noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {n r s : ℕ} {D : Set (RealSL (r+s))} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}
variable {hr : 0 < r} {hs : 0 < s} {c : ℝ≥0∞}

theorem radial_power_integral (hn : 0 < n) {H : ℝ} (hH : 0 ≤ H) :
    (∫⁻ α in Ioc (0:ℝ) H, ENNReal.ofReal (α^(n-1))) = ENNReal.ofReal (H^n/n) := by
  have hc : Continuous (fun α : ℝ => α^(n-1)) := by fun_prop
  have hi : Integrable (fun α : ℝ => α^(n-1)) (volume.restrict (Ioc 0 H)) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn' : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) H)] (fun α : ℝ => α^(n-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    exact pow_nonneg hα.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn',kim_power_integral hn hH]

theorem LowerEquation.single (h : LowerEquation hr hs c)
    (hd : MeasurableSet D) (td : KimDomain D)
    (h₁ : MeasurableSet D₁) (t₁ : KimDomain D₁) (h₂ : MeasurableSet D₂) (t₂ : KimDomain D₂)
    {H : ℝ} (hH : 0 ≤ H) :
    quotientIntegral D r H = c * haarMeasure r D₁ * haarMeasure s D₂ *
      ENNReal.ofReal (H^(r+s) / ((r+s:ℕ):ℝ)) := by
  have hq := h.quotient (Nat.zero_le s) hd td h₁ t₁ h₂ t₂ H H
  simp only [Nat.add_zero,flagCount_equal_rank] at hq
  have hn : 0 < r + s := by omega
  have hm : Measurable (fun α : ℝ => ENNReal.ofReal (α^(r+s-1))) := by fun_prop
  unfold quotientIntegral
  rw [hq]
  trans c * ∫⁻ α in Ioc (0:ℝ) H, ENNReal.ofReal (α^(r+s-1)) *
    (haarMeasure s D₂ * haarMeasure r D₁)
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [quotientIntegral_zero_radius D₂ hα]
  · rw [lintegral_mul_const _ hm,radial_power_integral hn hH]
    ac_rfl

theorem LowerEquation.density (h : LowerEquation hr hs c)
    (hd : MeasurableSet D) (td : KimDomain D)
    (h₁ : MeasurableSet D₁) (t₁ : KimDomain D₁) (h₂ : MeasurableSet D₂) (t₂ : KimDomain D₂) :
    c * haarMeasure r D₁ * haarMeasure s D₂ =
      quotientIntegral D r 1 * ENNReal.ofReal ((r+s:ℕ):ℝ) := by
  rw [h.single hd td h₁ t₁ h₂ t₂ zero_le_one,one_pow,mul_assoc _ (ENNReal.ofReal _),← ENNReal.ofReal_mul
    (by positivity),div_mul_cancel₀ _ (by positivity),ENNReal.ofReal_one,mul_one]

end LottTheorems.Simplex.Kim
