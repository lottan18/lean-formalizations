import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod

/-! A homogeneous integration lemma for the block decomposition
in Kim's Lemma 10. The acting group need not be unimodular.
Left translation removes the point from the inverse average. Right
translation contributes the same Haar multiplier to both test functions. -/
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim

variable {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
  [MulAction.IsPretransitive H X]
  (ν : Measure H) [ν.IsHaarMeasure] [SigmaFinite ν]
  (μ : Measure X) [SigmaFinite μ] [SMulInvariantMeasure H X μ]

def average (x : X) (f : X → ℝ≥0∞) := ∫⁻ h : H, f (h • x) ∂ν

def inverseAverage (x : X) (f : X → ℝ≥0∞) := ∫⁻ h : H, f (h⁻¹ • x) ∂ν

omit [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace X]
  [MeasurableSMul₂ H X] [SigmaFinite ν] in
theorem inverseAverage_eq (x y : X) (f : X → ℝ≥0∞) :
    inverseAverage ν x f = inverseAverage ν y f := by
  obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq H x y
  unfold inverseAverage
  rw [← lintegral_mul_left_eq_self (μ:=ν) (fun h : H => f (h⁻¹ • x)) u⁻¹]
  simp only [mul_inv_rev,inv_inv,mul_smul]

omit [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [BorelSpace H]
  [SecondCountableTopology H] [MulAction.IsPretransitive H X] [ν.IsHaarMeasure] in
theorem measurable_average (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun x => average ν x f) := by
  exact Measurable.lintegral_prod_left (μ:=ν) (f:=fun h x => f (h • x))
    (hf.comp measurable_smul)

theorem double_integral (x : X) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y, f y ∂μ) * inverseAverage ν x g =
    ∫⁻ y, g y * average ν y f ∂μ := by
  rw [← lintegral_mul_const _ hf]
  calc
    _ = ∫⁻ y, ∫⁻ h : H, f y * g (h⁻¹ • y) ∂ν ∂μ := by
      apply lintegral_congr
      intro y
      rw [inverseAverage_eq ν x y, inverseAverage, lintegral_const_mul (f:=fun h : H => g (h⁻¹ • y)) _
        (hg.comp (measurable_inv.smul measurable_const))]
    _ = ∫⁻ h : H, ∫⁻ y, f y * g (h⁻¹ • y) ∂μ ∂ν :=
      lintegral_lintegral_swap (f:=fun y h => f y * g (h⁻¹ • y))
        ((hf.comp measurable_fst).mul (hg.comp (measurable_snd.inv.smul measurable_fst))).aemeasurable
    _ = ∫⁻ h : H, ∫⁻ y, g y * f (h • y) ∂μ ∂ν := by
      apply lintegral_congr
      intro h
      have hm : Measurable (fun y => f y * g (h⁻¹ • y)) :=
        hf.mul (hg.comp (measurable_const.smul measurable_id))
      rw [← (measurePreserving_smul h μ).lintegral_comp hm]
      simp only [inv_smul_smul, mul_comm]
    _ = ∫⁻ y, ∫⁻ h : H, g y * f (h • y) ∂ν ∂μ :=
      lintegral_lintegral_swap (f:=fun h y => g y * f (h • y))
        ((hg.comp measurable_snd).mul (hf.comp measurable_smul)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul (f:=fun h : H => f (h • y)) _ (hf.comp (measurable_id.smul measurable_const)), average]

theorem average_smul (x : X) (u : H) {f : X → ℝ≥0∞} (hf : Measurable f) :
    average ν (u • x) f = (modularCharacterFun u : ℝ≥0∞) * average ν x f := by
  have hm : Measurable (fun h : H => f (h • x)) := hf.comp (measurable_id.smul measurable_const)
  have h := lintegral_map hm (show Measurable (fun x : H => x*u) from measurable_id.mul_const u) (μ:=ν)
  rw [map_right_mul_eq_modularCharacterFun_smul, lintegral_smul_measure] at h
  simpa only [average,mul_smul,ENNReal.smul_def,smul_eq_mul] using h.symm


/-- The same ratio of integrals is obtained on the acting group and
on the homogeneous space. The auxiliary cutoff only has to give a
nonzero finite inverse average. -/
theorem homogeneous_ratio (x : X) {f g a : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (ha : Measurable a)
    (h0 : inverseAverage ν x a ≠ 0) (hfin : inverseAverage ν x a ≠ ∞) :
    (∫⁻ y, f y ∂μ) * average ν x g = (∫⁻ y, g y ∂μ) * average ν x f := by
  apply (ENNReal.mul_left_inj h0 hfin).mp
  rw [mul_right_comm, mul_right_comm (∫⁻ y, g y ∂μ),
    double_integral ν μ x hf ha, double_integral ν μ x hg ha,
    ← lintegral_mul_const (f:=fun y => a y * average ν y f) _ (ha.mul (measurable_average ν _ hf)),
    ← lintegral_mul_const (f:=fun y => a y * average ν y g) _ (ha.mul (measurable_average ν _ hg))]
  apply lintegral_congr
  intro y
  obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq H x y
  rw [average_smul ν x u hf, average_smul ν x u hg]
  simp only [mul_assoc,mul_left_comm,mul_comm]

end LottTheorems.Simplex.Kim
end
