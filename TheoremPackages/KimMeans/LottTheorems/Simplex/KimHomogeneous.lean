import LottTheorems.Simplex.KimHaar

/-! Measure factor in the compact times parabolic integration formula.
A compact neighbourhood fixes the normalization simultaneously for
all nonnegative measurable integrands, including unbounded counts. -/
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal Pointwise
noncomputable section
namespace LottTheorems.Simplex.Kim

variable {H X : Type*} [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction H X] [ContinuousSMul H X] [MeasurableSMul₂ H X]
  [MulAction.IsPretransitive H X]
  (ν : Measure H) [ν.IsHaarMeasure] [SigmaFinite ν]
  (μ : Measure X) [SigmaFinite μ] [SMulInvariantMeasure H X μ]
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

theorem orbit_integral (x : X)
    (hcompact : ∀ A : Set X, IsCompact A → IsCompact ((fun h : H => h • x) ⁻¹' A)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ y, f y ∂μ) = c * ∫⁻ h : H, f (h • x) ∂ν := by
  obtain ⟨A,hA,hx⟩ := exists_compact_mem_nhds x
  let a := A.indicator (fun _ => (1 : ℝ≥0∞))
  let S := (fun h : H => h • x) ⁻¹' A
  have hS : IsCompact S := hcompact A hA
  have hs : S ∈ 𝓝 (1:H) :=
    (continuous_id.smul continuous_const : Continuous (fun h : H => h • x)).continuousAt
      (by simpa using hx)
  have hs' : S⁻¹ ∈ 𝓝 (1:H) :=
    (continuous_inv : Continuous (fun h : H => h⁻¹)).continuousAt (by simpa using hs)
  have ha : Measurable a := measurable_const.indicator hA.measurableSet
  have hu : average ν x a = ν S := by
    change (∫⁻ h : H, S.indicator (fun _ => (1:ℝ≥0∞)) h ∂ν) = _
    rw [lintegral_indicator hS.measurableSet, setLIntegral_one]
  have hu' : inverseAverage ν x a = ν S⁻¹ := by
    change (∫⁻ h : H, (S⁻¹).indicator (fun _ => (1:ℝ≥0∞)) h ∂ν) = _
    rw [lintegral_indicator hS.inv.measurableSet, setLIntegral_one]
  have hm : (∫⁻ y, a y ∂μ) = μ A := by
    unfold a
    rw [lintegral_indicator hA.measurableSet,setLIntegral_one]
  have hν := measure_pos_of_mem_nhds ν hs
  have hμ := measure_pos_of_mem_nhds μ hx
  refine ⟨μ A / ν S,ENNReal.div_pos hμ.ne' hS.measure_lt_top.ne,
    ENNReal.div_lt_top hA.measure_lt_top.ne hν.ne',?_⟩
  intro f hf
  have hh := homogeneous_ratio ν μ x hf ha ha
    (by rw [hu']; exact (measure_pos_of_mem_nhds ν hs').ne') (by rw [hu']; exact hS.inv.measure_lt_top.ne)
  rw [hu,hm] at hh
  change _ = μ A / ν S * average ν x f
  apply (ENNReal.mul_left_inj hν.ne' hS.measure_lt_top.ne).mp
  rw [hh,mul_right_comm (μ A / ν S),ENNReal.div_mul_cancel hν.ne' hS.measure_lt_top.ne]

end LottTheorems.Simplex.Kim
end
