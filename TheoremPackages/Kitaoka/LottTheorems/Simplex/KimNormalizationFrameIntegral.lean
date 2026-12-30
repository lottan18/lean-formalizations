import LottTheorems.Simplex.KimNormalizationFrameComparison
import LottTheorems.Simplex.KimDiagonalCutoff
import LottTheorems.Simplex.KimBothOrders

/-! # The first unfolding in terms of the quotient count

Kim §5. The constant from slicing the Haar measure is independent
of the rank in the quotient and of both height cutoffs. -/

noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}

theorem sum_slab_measures (hr : 0 < r) (hs : 0 < s)
    (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) (k : ℕ) (H₁ H₂ : ℝ) :
    (∑' G : Fibre r s (r+k), parabolicMeasure hr hs
      (slab G H₁ H₂ ∩ cellDomain hr hs D₁ D₂)) =
      ∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal (α^(r+s-1)) *
        (quotientIntegral D₂ k (quotientRadius k s H₂ α) * haarMeasure r D₁) := by
  let E := sectionOf hr hs (diagonalDomain D₁ D₂)
  have hE : MeasurableSet E := measurable_sectionOf hr hs (measurable_diagonalDomain h₁ h₂)
  trans ∫⁻ p in E, ∑' G : Fibre r s (r+k),
    (slab G H₁ H₂).indicator (fun _ => (1:ℝ≥0∞)) p ∂parabolicMeasure hr hs
  · rw [lintegral_tsum (fun G => (measurable_const.indicator
      (slab_measurable G H₁ H₂)).aemeasurable)]
    apply tsum_congr
    intro G
    rw [setLIntegral_indicator (slab_measurable _ _ _),setLIntegral_one]
    rfl
  · unfold quotientIntegral
    rw [← lintegral_sectionOf_quotient hr hs h₁ h₂ H₁ (measurable_quotientCount_radius k s H₂)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hE] with p hp
    exact fibre_sum_on_section hr hs hp k H₁ H₂

theorem LowerEquation.quotient {hr : 0 < r} {hs : 0 < s} {c : ℝ≥0∞}
    (h : LowerEquation hr hs c) {k : ℕ} (hk : k ≤ s)
    {D : Set (RealSL (r+s))} (hd : MeasurableSet D) (td : KimDomain D)
    (h₁ : MeasurableSet D₁) (t₁ : KimDomain D₁) (h₂ : MeasurableSet D₂) (t₂ : KimDomain D₂)
    (H₁ H₂ : ℝ) :
    (∫⁻ x in D, transportedFlagCount (inverseFrame x).toContinuousLinearMap r (r+k) H₁ H₂
      ∂haarMeasure (r+s)) =
      c * ∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal (α^(r+s-1)) *
        (quotientIntegral D₂ k (quotientRadius k s H₂ α) * haarMeasure r D₁) := by
  obtain ⟨B⟩ := quotient_nonempty hk
  rw [h (fibreEquiv r s k B) hd td h₁ t₁ h₂ t₂ H₁ H₂,
    sum_slab_measures hr hs h₁ h₂ k H₁ H₂]

theorem reduction_quotient (hr : 0 < r) (hs : 0 < s) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      ∀ {k : ℕ}, k ≤ s → ∀ {D : Set (RealSL (r+s))}
        {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)},
        MeasurableSet D → KimDomain D →
        MeasurableSet D₁ → KimDomain D₁ → MeasurableSet D₂ → KimDomain D₂ →
        ∀ H₁ H₂ : ℝ, (∫⁻ x in D,
          transportedFlagCount (inverseFrame x).toContinuousLinearMap r (r+k) H₁ H₂
            ∂haarMeasure (r+s)) =
          c * ∫⁻ α in Ioc (0:ℝ) H₁, ENNReal.ofReal (α^(r+s-1)) *
            (quotientIntegral D₂ k (quotientRadius k s H₂ α) * haarMeasure r D₁) := by
  obtain ⟨c,hc,ht,h⟩ := reduction hr hs
  refine ⟨c,hc,ht,?_⟩
  intro k hk D D₁ D₂ hd td h₁ t₁ h₂ t₂ H₁ H₂
  exact LowerEquation.quotient h hk hd td h₁ t₁ h₂ t₂ H₁ H₂

end LottTheorems.Simplex.Kim
