import LottTheorems.Simplex.KimDiagonalSection

/-! # The upper height cutoff

The radial coordinate equals |det A|⁻¹. Thus imposing the first
height cutoff on the fixed fundamental domain restricts the
radial integral to (0,H]. When only the second frame matters,
the first frame contributes the measure of its domain. -/

noncomputable section
open MeasureTheory Matrix SimplexDensity.UnimodularSpace
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}

theorem lintegral_sectionOf_cutoff (hr : 0 < r) (hs : 0 < s)
    (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    (H : ℝ) {f : ℝ × RealSL r × RealSL s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in sectionOf hr hs (diagonalDomain D₁ D₂),
      if |(tl p).det|⁻¹ ≤ H then f (radialFrames hr hs p) else 0 ∂parabolicMeasure hr hs) =
      ∫⁻ α in Set.Ioc (0:ℝ) H, ENNReal.ofReal (α^(r+s-1)) *
        (∫⁻ a in D₁, ∫⁻ d in D₂, f (α,a,d) ∂haarMeasure s ∂haarMeasure r) := by
  classical
  let g := (Prod.fst ⁻¹' Set.Iic H).indicator f
  have hg : Measurable g := hf.indicator (measurableSet_Iic.preimage measurable_fst)
  have ht (p : P r s) : g (radialFrames hr hs p) =
      if |(tl p).det|⁻¹ ≤ H then f (radialFrames hr hs p) else 0 := by
    simp only [g,Set.indicator,Set.mem_preimage,Set.mem_Iic,radialFrames_first]
  simp_rw [← ht]
  rw [lintegral_sectionOf_radial hr hs h₁ h₂ hg]
  let F := fun α : ℝ => ENNReal.ofReal (α^(r+s-1)) *
    (∫⁻ a in D₁, ∫⁻ d in D₂, f (α,a,d) ∂haarMeasure s ∂haarMeasure r)
  trans ∫⁻ α in Set.Ioi (0:ℝ), (Set.Iic H).indicator F α
  · apply lintegral_congr
    intro α
    by_cases h : α ≤ H <;> simp [g,F,Set.indicator,h]
  · rw [lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm,Set.Ioi_inter_Iic]

theorem lintegral_sectionOf_quotient (hr : 0 < r) (hs : 0 < s)
    (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    (H : ℝ) {f : ℝ × RealSL s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in sectionOf hr hs (diagonalDomain D₁ D₂), if |(tl p).det|⁻¹ ≤ H then
        f (|(tl p).det|⁻¹,(radialFrames hr hs p).2.2) else 0 ∂parabolicMeasure hr hs) =
      ∫⁻ α in Set.Ioc (0:ℝ) H, ENNReal.ofReal (α^(r+s-1)) *
        ((∫⁻ d in D₂, f (α,d) ∂haarMeasure s) * haarMeasure r D₁) := by
  have hg : Measurable fun x : ℝ × RealSL r × RealSL s => f (x.1,x.2.2) :=
    hf.comp (measurable_fst.prodMk measurable_snd.snd)
  simpa only [radialFrames_first,setLIntegral_const] using
    lintegral_sectionOf_cutoff hr hs h₁ h₂ H hg

end LottTheorems.Simplex.Kim
