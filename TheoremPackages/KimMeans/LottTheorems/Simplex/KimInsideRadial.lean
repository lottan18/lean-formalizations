import LottTheorems.Simplex.KimInsideComparison

/-! Evaluation of the radial integral when the larger lattice is chosen first. -/
open MeasureTheory Set SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim.Inside
variable {r s k : ℕ}

theorem insideRadius_nonneg (k r : ℕ) {H : ℝ} (h : 0 ≤ H) (α : ℝ) :
    0 ≤ insideRadius k r H α := div_nonneg h (Real.exp_pos _).le

theorem insideRadius_pow (k : ℕ) (hr : 0 < r) (H : ℝ) {α : ℝ} (hα : 0 < α) :
    insideRadius k r H α ^ r = H ^ r / α ^ k := by
  rw [insideRadius,div_pow,← Real.exp_nat_mul]
  have h : (r:ℝ) ≠ 0 := by positivity
  rw [show (r:ℝ) * (Real.log α / r * k) = k * Real.log α by field_simp,
    Real.exp_nat_mul,Real.exp_log hα]

theorem insideDensity (hr : 0 < r) (hs : 0 < s) (hk : k ≤ r) (H : ℝ)
    {α : ℝ} (hα : 0 < α) :
    α ^ (r+s-1) * insideRadius k r H α ^ r = H ^ r * α ^ (r+s-k-1) := by
  rw [insideRadius_pow _ hr _ hα,show r+s-1 = r+s-k-1+k by omega,pow_add]
  have hn := pow_ne_zero k hα.ne'
  field_simp

theorem insideRadial (hr : 0 < r) (hs : 0 < s) (hk : k ≤ r)
    {C H₁ H₂ : ℝ} (hc : 0 ≤ C) (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂) :
    (∫⁻ α in Ioc (0:ℝ) H₂, ENNReal.ofReal (C * (α ^ (r+s-1) *
      insideRadius k r H₁ α ^ r))) =
      ENNReal.ofReal (C * H₁ ^ r * (H₂ ^ (r+s-k) / (r+s-k:ℕ))) := by
  have hh : 0 < r+s-k := by omega
  let c := C * H₁^r
  have hp : 0 ≤ c := mul_nonneg hc (pow_nonneg h₁ _)
  have hcont : Continuous (fun α : ℝ => c * α^(r+s-k-1)) := by fun_prop
  have hi : Integrable (fun α : ℝ => c * α^(r+s-k-1)) (volume.restrict (Ioc 0 H₂)) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) H₂)] (fun α : ℝ => c * α^(r+s-k-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    exact mul_nonneg hp (pow_nonneg hα.1.le _)
  trans (∫⁻ α in Ioc (0:ℝ) H₂, ENNReal.ofReal (c * α ^ (r+s-k-1)))
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [insideDensity hr hs hk H₁ hα.1,← mul_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
    kim_power_integral hh h₂]

end LottTheorems.Simplex.Kim.Inside
end
