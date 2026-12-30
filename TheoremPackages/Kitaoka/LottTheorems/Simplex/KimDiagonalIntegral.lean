import LottTheorems.Simplex.KimDiagonalDomain
import LottTheorems.Simplex.KimDiagonalVolume

/-! # Integration over the diagonal section

The sign is fixed on this section. Its counting measure contributes
one, leaving ordinary Lebesgue measure in t and the Haar measures
on the two normalized frames. Integrating out the unipotent cell
and setting α = exp t now gives the weight α^(r+s−1). -/

noncomputable section
open MeasureTheory Matrix SimplexDensity.UnimodularSpace
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {T : Set ℝ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}

theorem diagonalDomain_eq (D₁ : Set (RealSL r)) (D₂ : Set (RealSL s)) :
    diagonalDomain D₁ D₂ = {false} ×ˢ Set.univ ×ˢ D₁ ×ˢ D₂ := by
  ext y
  simp [diagonalDomain]

theorem lintegral_diagonalCoords {f : DiagCoords r s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in {false} ×ˢ T ×ˢ D₁ ×ˢ D₂, f y ∂diagonalMeasure r s) =
      ∫⁻ t in T, ∫⁻ a in D₁, ∫⁻ d in D₂,
        f (false,t,a,d) ∂haarMeasure s ∂haarMeasure r := by
  rw [diagonalMeasure,setLIntegral_prod _ hf.aemeasurable,lintegral_singleton,
    Measure.count_singleton,mul_one]
  have h : Measurable fun y => f (false,y) := hf.comp measurable_prodMk_left
  rw [setLIntegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro t
  have ht : Measurable fun z => f (false,t,z) := h.comp measurable_prodMk_left
  exact setLIntegral_prod _ ht.aemeasurable

theorem lintegral_diagonal_with_cells (hr : 0 < r) (hs : 0 < s)
    (hT : MeasurableSet T) (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    {f : ℝ × RealSL r × RealSL s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in diagonalSection hr hs ({false} ×ˢ T ×ˢ D₁ ×ˢ D₂),
       f (Real.exp z.1.2.1, z.1.2.2) ∂(diagonalMeasure r s).prod (blockVolume r s)) =
      ∫⁻ α in Real.exp '' T, ENNReal.ofReal (α^(r+s-1)) *
        (∫⁻ a in D₁, ∫⁻ d in D₂, f (α,a,d) ∂haarMeasure s ∂haarMeasure r) := by
  have hE := (measurableSet_singleton false).prod (hT.prod (h₁.prod h₂))
  have h : Measurable fun y : DiagCoords r s => f (Real.exp y.2.1,y.2.2) :=
    hf.comp ((Real.continuous_exp.measurable.comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hw : Measurable fun y : DiagCoords r s => ENNReal.ofReal ((Real.exp y.2.1)^(r+s)) :=
    ((Real.continuous_exp.measurable.comp measurable_snd.fst).pow_const _).ennreal_ofReal
  have hwf : Measurable fun y : DiagCoords r s =>
      ENNReal.ofReal ((Real.exp y.2.1)^(r+s)) * f (Real.exp y.2.1,y.2.2) := hw.mul h
  rw [lintegral_diagonalSection hr hs hE h,lintegral_diagonalCoords hwf,
    ← diagonal_substitution_on (show 0 < r+s by omega) hT]
  apply lintegral_congr
  intro t
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro a
  exact lintegral_const_mul' (μ:=(haarMeasure s).restrict D₂) (ENNReal.ofReal ((Real.exp t)^(r+s)))
    (fun d => f (Real.exp t,a,d)) ENNReal.ofReal_ne_top

theorem lintegral_diagonalDomain_with_cells (hr : 0 < r) (hs : 0 < s)
    (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    {f : ℝ × RealSL r × RealSL s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in diagonalSection hr hs (diagonalDomain D₁ D₂),
       f (Real.exp z.1.2.1,z.1.2.2) ∂(diagonalMeasure r s).prod (blockVolume r s)) =
      ∫⁻ α in Set.Ioi (0:ℝ), ENNReal.ofReal (α^(r+s-1)) *
        (∫⁻ a in D₁, ∫⁻ d in D₂, f (α,a,d) ∂haarMeasure s ∂haarMeasure r) := by
  rw [diagonalDomain_eq,lintegral_diagonal_with_cells hr hs MeasurableSet.univ h₁ h₂ hf,
    Set.image_univ,Real.range_exp]

end LottTheorems.Simplex.Kim
