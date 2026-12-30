import LottTheorems.Simplex.KimInsideComparison
import LottTheorems.Simplex.KimNormalizationFrameIntegral

/-! Integration first over the primitive sublattice inside a larger one. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}
namespace Inside

theorem integral_inner (hr : 0 < r) (hs : 0 < s)
    (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    (H : ℝ) {f : ℝ × RealSL r → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in sectionOf hr hs (diagonalDomain D₁ D₂), if |(tl p).det|⁻¹ ≤ H then
        f (|(tl p).det|⁻¹,(radialFrames hr hs p).2.1) else 0 ∂parabolicMeasure hr hs) =
      ∫⁻ α in Ioc (0:ℝ) H, ENNReal.ofReal (α^(r+s-1)) *
        ((∫⁻ a in D₁, f (α,a) ∂haarMeasure r) * haarMeasure s D₂) := by
  have hg : Measurable fun x : ℝ × RealSL r × RealSL s => f (x.1,x.2.1) :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst)
  have he := lintegral_sectionOf_cutoff hr hs h₁ h₂ H hg
  simp only [radialFrames_first,setLIntegral_const] at he
  rw [he]
  refine setLIntegral_congr_fun measurableSet_Ioc fun α _ => ?_
  rw [lintegral_mul_const _ (show Measurable (fun a : RealSL r => f (α,a)) from
    hf.comp (measurable_const.prodMk measurable_id))]

theorem measurable_inside (k r : ℕ) (H : ℝ) :
    Measurable (fun z : ℝ × RealSL r => quotientCount k (insideRadius k r H z.1) z.2) :=
  (measurable_quotientCount k r).comp
    (((measurable_radius k r H).comp measurable_fst).prodMk measurable_snd)

theorem sum_slab_measures (hr : 0 < r) (hs : 0 < s)
    (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) (k : ℕ) (H₁ H₂ : ℝ) :
    (∑' G : Inner r s k, parabolicMeasure hr hs
      (slab G H₁ H₂ ∩ cellDomain hr hs D₁ D₂)) =
      ∫⁻ α in Ioc (0:ℝ) H₂, ENNReal.ofReal (α^(r+s-1)) *
        (quotientIntegral D₁ k (insideRadius k r H₁ α) * haarMeasure s D₂) := by
  let E := sectionOf hr hs (diagonalDomain D₁ D₂)
  have hE : MeasurableSet E := measurable_sectionOf hr hs (measurable_diagonalDomain h₁ h₂)
  trans ∫⁻ p in E, ∑' G : Inner r s k,
    (slab G H₁ H₂).indicator (fun _ => (1:ℝ≥0∞)) p ∂parabolicMeasure hr hs
  · rw [lintegral_tsum (fun G => (measurable_const.indicator
      (slab_measurable G H₁ H₂)).aemeasurable)]
    apply tsum_congr
    intro G
    rw [setLIntegral_indicator (slab_measurable _ _ _),setLIntegral_one]
    rfl
  · unfold quotientIntegral
    rw [← integral_inner hr hs h₁ h₂ H₂ (measurable_inside k r H₁)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hE] with p hp
    exact fibre_sum_on_section hr hs hp k H₁ H₂

end Inside

open Inside in
theorem UpperEquation.inside {hr : 0 < r} {hs : 0 < s} {c : ℝ≥0∞}
    (h : UpperEquation hr hs c) {k : ℕ} (hpos : 0 < k) (hk : k ≤ r)
    {D : Set (RealSL (r+s))} (hd : MeasurableSet D) (td : KimDomain D)
    (h₁ : MeasurableSet D₁) (t₁ : KimDomain D₁) (h₂ : MeasurableSet D₂) (t₂ : KimDomain D₂)
    (H₁ H₂ : ℝ) :
    (∫⁻ x in D, transportedFlagCount (inverseFrame x).toContinuousLinearMap k r H₁ H₂
      ∂haarMeasure (r+s)) =
      c * ∫⁻ α in Ioc (0:ℝ) H₂, ENNReal.ofReal (α^(r+s-1)) *
        (quotientIntegral D₁ k (insideRadius k r H₁ α) * haarMeasure s D₂) := by
  obtain ⟨B⟩ := quotient_nonempty hk
  rw [h hpos (Inside.insideEquiv r s k B) hd td h₁ t₁ h₂ t₂ H₁ H₂,
    Inside.sum_slab_measures hr hs h₁ h₂ k H₁ H₂]

end LottTheorems.Simplex.Kim
end
