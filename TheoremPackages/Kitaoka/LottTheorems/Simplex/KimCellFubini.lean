import LottTheorems.Simplex.KimCellVolume
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integration in the unipotent variable

The diagonal blocks may vary measurably with the base point.
Tonelli and the change of variables on each fiber reduce integration
over the section to integration over the base with weight
|det A|⁻ˢ |det D|ʳ when the integrand is independent of U. -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s t : ℕ} {X : Type*} [MeasurableSpace X]

theorem measurable_block_mul {A : X → Block r s} {D : X → Block s t}
    (hA : Measurable A) (hD : Measurable D) : Measurable fun x => A x * D x := by
  have h : Continuous fun x : Block r s × Block s t => x.1 * x.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact h.measurable.comp (hA.prodMk hD)

theorem measurable_block_inv {A : X → Block r r} (hA : Measurable A) :
    Measurable fun x => (A x)⁻¹ := by
  have h₁ : Continuous fun U : Block r r => U.det := continuous_id.matrix_det
  have h₂ : Continuous fun U : Block r r => U.adjugate := continuous_id.matrix_adjugate
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (h₁.measurable.comp hA).inv.smul (h₂.measurable.comp hA)

variable {A : X → Block r r} {D : X → Block s s} {E : Set X}

def unipotentSection (A : X → Block r r) (D : X → Block s s) (E : Set X) :
    Set (X × Block r s) :=
  {x | x.1 ∈ E ∧ x.2 ∈ unipotentCell (A x.1) (D x.1)}

theorem measurable_cellCoordinates (hA : Measurable A) (hD : Measurable D) :
    Measurable fun x : X × Block r s => A x.1 * x.2 * (D x.1)⁻¹ :=
  measurable_block_mul (measurable_block_mul (hA.comp measurable_fst) measurable_snd)
    ((measurable_block_inv hD).comp measurable_fst)

theorem measurable_unipotentSection (hA : Measurable A) (hD : Measurable D)
    (hE : MeasurableSet E) : MeasurableSet (unipotentSection A D E) :=
  (hE.preimage measurable_fst).inter
    ((measurable_unitCell r s).preimage (measurable_cellCoordinates hA hD))

theorem lintegral_unipotentSection (μ : Measure X) (hA : Measurable A) (hD : Measurable D)
    (hE : MeasurableSet E) (h₁ : ∀ x ∈ E, (A x).det ≠ 0) (h₂ : ∀ x ∈ E, (D x).det ≠ 0)
    {f : X × Block r s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in unipotentSection A D E, f (z.1, A z.1 * z.2 * (D z.1)⁻¹)
      ∂μ.prod (blockVolume r s)) =
    ∫⁻ x in E, ENNReal.ofReal (|(A x).det|⁻¹ ^ s * |(D x).det| ^ r) *
      (∫⁻ V in unitCell r s, f (x,V) ∂blockVolume r s) ∂μ := by
  classical
  have hm := measurable_unipotentSection hA hD hE
  have h : Measurable fun z : X × Block r s => f (z.1,A z.1 * z.2 * (D z.1)⁻¹) :=
    hf.comp (measurable_fst.prodMk (measurable_cellCoordinates hA hD))
  rw [← lintegral_indicator hm,lintegral_prod _ (h.indicator hm).aemeasurable,
    ← lintegral_indicator hE]
  apply lintegral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    have hg : Measurable fun V : Block r s => f (x,V) := hf.comp measurable_prodMk_left
    rw [← lintegral_unipotentCell (h₁ x hx) (h₂ x hx) hg,
      ← lintegral_indicator (measurable_unipotentCell _ _)]
    apply lintegral_congr_ae
    filter_upwards with U
    simp only [Set.indicator,unipotentSection,Set.mem_ofPred_eq,hx,true_and]
  · simp [Set.indicator,unipotentSection,hx]

theorem lintegral_unipotentSection_base (μ : Measure X) (hA : Measurable A) (hD : Measurable D)
    (hE : MeasurableSet E) (h₁ : ∀ x ∈ E, (A x).det ≠ 0) (h₂ : ∀ x ∈ E, (D x).det ≠ 0)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in unipotentSection A D E, f z.1 ∂μ.prod (blockVolume r s)) =
    ∫⁻ x in E, ENNReal.ofReal (|(A x).det|⁻¹ ^ s * |(D x).det| ^ r) * f x ∂μ := by
  simpa only [Function.comp_apply,setLIntegral_const,volume_unitCell,mul_one] using
    lintegral_unipotentSection μ hA hD hE h₁ h₂ (hf.comp measurable_fst)

theorem volume_unipotentSection (μ : Measure X) (hA : Measurable A) (hD : Measurable D)
    (hE : MeasurableSet E) (h₁ : ∀ x ∈ E, (A x).det ≠ 0) (h₂ : ∀ x ∈ E, (D x).det ≠ 0) :
    μ.prod (blockVolume r s) (unipotentSection A D E) =
    ∫⁻ x in E, ENNReal.ofReal (|(A x).det|⁻¹ ^ s * |(D x).det| ^ r) ∂μ := by
  simpa only [setLIntegral_const,one_mul,mul_one] using
    lintegral_unipotentSection_base μ hA hD hE h₁ h₂ (f:=fun _ => 1) measurable_const

end LottTheorems.Simplex.Kim
