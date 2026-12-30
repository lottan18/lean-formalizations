import LottTheorems.Simplex.FlagDomain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Kim, arXiv:2005.10874, §5, k = 2.
The first determinant is α. The quotient lattice has covolume 1/α,
so the rank b−r mean on the quotient contributes α^(b−r).
The determinant cutoff for this mean is H₂/α. -/
namespace LottTheorems.Simplex
open MeasureTheory Set SimplexDensity.UnimodularSpace SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section

theorem kim_radial_density {n r b : ℕ} (hr : 0 < r) (hrb : r < b) (hb : b < n)
    (H₂ : ℝ) {α : ℝ} (ha : 0 < α) :
    α ^ (n-1) * α ^ (b-r) * (H₂ / α) ^ (n-r) =
    H₂ ^ (n-r) * α ^ (b-1) := by
  rw [← pow_add, div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ ha.ne'),
    show n-1+(b-r) = b-1+(n-r) by omega, pow_add]
  ring

theorem kim_power_integral {b : ℕ} (hb : 0 < b) {H : ℝ} (hH : 0 ≤ H) :
    ∫ x in Ioc 0 H, x ^ (b - 1) = H ^ b / b := by
  rw [← intervalIntegral.integral_of_le hH, integral_pow, Nat.sub_add_cancel hb,
    zero_pow hb.ne', sub_zero, ← Nat.cast_succ, show (b-1).succ = b by omega]

/-- The exact integral in the penultimate display of the two-step calculation.
The open lower endpoint removes all divisions by zero, including when H₁ = 0. -/
theorem kim_two_step_radial {n r b : ℕ} (hr : 0 < r) (hrb : r < b) (hb : b < n)
    {H₁ H₂ : ℝ} (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂) :
    (∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal
      ((n:ℝ) * kimLatticeCoefficient n r * kimLatticeCoefficient (n-r) (b-r) *
        (α ^ (n-1) * α ^ (b-r) * (H₂ / α) ^ (n-r)))) =
    ENNReal.ofReal (kimTwoFlagCoefficient n r b * H₁ ^ b * H₂ ^ (n-r)) := by
  let c := (n:ℝ) * kimLatticeCoefficient n r * kimLatticeCoefficient (n-r) (b-r) *
    H₂ ^ (n-r)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (kimLatticeCoefficient_nonneg _ _)) (kimLatticeCoefficient_nonneg _ _)) (by positivity)
  have hcont : Continuous (fun α : ℝ => c * α^(b-1)) := by fun_prop
  have hi : Integrable (fun α : ℝ => c * α^(b-1)) (volume.restrict (Ioc 0 H₁)) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) H₁)] (fun α : ℝ => c * α^(b-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    exact mul_nonneg hc (pow_nonneg hα.1.le _)
  trans (∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal (c * α ^ (b-1)))
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [kim_radial_density hr hrb hb H₂ hα.1, ← mul_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    kim_power_integral (by omega) h₁]
  congr 1
  unfold c kimTwoFlagCoefficient
  ring

end
end LottTheorems.Simplex
