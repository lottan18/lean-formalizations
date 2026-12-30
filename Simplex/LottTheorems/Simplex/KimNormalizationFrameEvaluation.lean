import LottTheorems.Simplex.KimNormalizationFramePower

/-! # Evaluation of the first unfolding

Apply the one-step formula in dimension s to the normalized quotient.
After raising its cutoff to the s-th power, the integrand is the
radial expression in the two-step calculation of Kim, §5. -/

noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s k : ℕ} {D : Set (RealSL (r+s))} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}
variable {hr : 0 < r} {hs : 0 < s} {c : ℝ≥0∞}

theorem LowerEquation.scale (h : LowerEquation hr hs c)
    (hd : MeasurableSet D) (td : KimDomain D)
    (h₁ : MeasurableSet D₁) (t₁ : KimDomain D₁) (h₂ : MeasurableSet D₂) (t₂ : KimDomain D₂)
    {H : ℝ} (hH : 0 ≤ H) :
    quotientIntegral D r H = quotientIntegral D r 1 * ENNReal.ofReal (H^(r+s)) := by
  rw [h.single hd td h₁ t₁ h₂ t₂ hH,h.density hd td h₁ t₁ h₂ t₂,mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),mul_div_cancel₀ _ (by positivity)]

def quotientDensity (r s k : ℕ) (H α : ℝ) : ℝ :=
  kimLatticeCoefficient s k * (α^(r+s-1) * α^k * (H/α)^s)

theorem measurable_quotientDensity (r s k : ℕ) (H : ℝ) :
    Measurable (fun α => ENNReal.ofReal (quotientDensity r s k H α)) := by
  unfold quotientDensity
  fun_prop

theorem lintegral_quotientDensity (r : ℕ) (hs : 0 < s) (D₁ : Set (RealSL r))
    (hq : ∀ H : ℝ, 0 ≤ H → quotientIntegral D₂ k H =
      haarMeasure s D₂ * ENNReal.ofReal (kimLatticeCoefficient s k * H^s))
    (H₁ : ℝ) {H₂ : ℝ} (hH₂ : 0 ≤ H₂) :
    (∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal (α^(r+s-1)) *
      (quotientIntegral D₂ k (quotientRadius k s H₂ α) * haarMeasure r D₁)) =
    (haarMeasure r D₁ * haarMeasure s D₂) *
      ∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal (quotientDensity r s k H₂ α) := by
  rw [← lintegral_const_mul _ (measurable_quotientDensity r s k H₂)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
  have hα' := hα.1
  rw [hq _ (quotientRadius_nonneg hH₂ hα'.le k s),quotientRadius_pow k hs H₂ hα',
    quotientDensity,ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg s k),
    ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg s k),
    mul_assoc (α^(r+s-1)),ENNReal.ofReal_mul (pow_nonneg hα'.le (r+s-1))]
  ac_rfl

theorem quotientDensity_integral (hr : 0 < r) (hk : 0 < k) (hks : k < s)
    {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) :
    ENNReal.ofReal (((r+s:ℕ):ℝ) * kimLatticeCoefficient (r+s) r) *
      (∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal (quotientDensity r s k H₂ α)) =
    ENNReal.ofReal (kimTwoFlagCoefficient (r+s) r (r+k) * H₁^(r+k) * H₂^s) := by
  have h := kim_two_step_radial hr (by omega : r < r+k) (by omega : r+k < r+s) hH₁ hH₂
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at h
  rw [← h,← lintegral_const_mul _ (measurable_quotientDensity r s k H₂)]
  apply lintegral_congr
  intro α
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (kimLatticeCoefficient_nonneg _ _)),
    quotientDensity,← mul_assoc]

end LottTheorems.Simplex.Kim
