import LottTheorems.Simplex.KimNormalizationFrameEvaluation
import LottTheorems.Simplex.KimNormalizationFrameRecurrence

/-! # Passage from one-step averages to the two-step mean

Only the value at height one is needed for the first member.
The second mean is in the smaller dimension s. -/

noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s k : ℕ} {D : Set (RealSL (r+s))} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}
variable {hr : 0 < r} {hs : 0 < s} {c : ℝ≥0∞}

theorem LowerEquation.flag_mean (h : LowerEquation hr hs c)
    (hk : 0 < k) (hks : k < s)
    (hd : MeasurableSet D) (td : KimDomain D)
    (h₁ : MeasurableSet D₁) (t₁ : KimDomain D₁) (h₂ : MeasurableSet D₂) (t₂ : KimDomain D₂)
    (hfirst : quotientIntegral D r 1 =
      haarMeasure (r+s) D * ENNReal.ofReal (kimLatticeCoefficient (r+s) r))
    (hsecond : ∀ H : ℝ, 0 ≤ H → quotientIntegral D₂ k H =
      haarMeasure s D₂ * ENNReal.ofReal (kimLatticeCoefficient s k * H^s))
    {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) :
    (∫⁻ x in D, transportedFlagCount (inverseFrame x).toContinuousLinearMap r (r+k) H₁ H₂
      ∂haarMeasure (r+s)) = haarMeasure (r+s) D *
      ENNReal.ofReal (kimTwoFlagCoefficient (r+s) r (r+k) * H₁^(r+k) * H₂^s) := by
  rw [h.quotient hks.le hd td h₁ t₁ h₂ t₂ H₁ H₂,
    lintegral_quotientDensity r hs D₁ hsecond H₁ hH₂,← mul_assoc,← mul_assoc c,
    h.density hd td h₁ t₁ h₂ t₂,hfirst,← quotientDensity_integral hr hk hks hH₁ hH₂,
    ENNReal.ofReal_mul (by positivity)]
  ac_rfl

end LottTheorems.Simplex.Kim
