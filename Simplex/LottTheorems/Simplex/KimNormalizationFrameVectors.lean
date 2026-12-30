import LottTheorems.Simplex.KimNormalizationFrameGrid

/-! # Counting all vectors in a ball

The closed ball includes the origin. We use both its finite
cardinality and its expansion as a measurable sum of indicators. -/

noncomputable section
open MeasureTheory Module Set SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped Pointwise ENNReal
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

def shortVectors (x : RealSL n) (H : ℝ) : Set (Fin n → ℤ) :=
  {z | ‖vectorAt x z‖ ≤ H}

theorem shortVectors_finite (x : RealSL n) (H : ℝ) : (shortVectors x H).Finite := by
  have h : (Metric.closedBall (0:Ambient n) H ∩ (frameGrid x : Set (Ambient n))).Finite := by
    change ((_ : Set (Ambient n)) ∩ (frameGrid x).toAddSubgroup).Finite
    have : DiscreteTopology (frameGrid x).toAddSubgroup :=
      inferInstanceAs (DiscreteTopology (frameGrid x))
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  apply Set.Finite.of_finite_image (f := vectorAt x) _ (vectorAt_injective x).injOn
  refine h.subset ?_
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hz,
    (mem_frameGrid x _).mpr ⟨z,rfl⟩⟩

instance (x : RealSL n) (H : ℝ) : Finite (shortVectors x H) :=
  (shortVectors_finite x H).to_subtype

def vectorCount (H : ℝ) (x : RealSL n) : ℝ≥0∞ := Nat.card (shortVectors x H)

theorem vectorCount_eq_tsum (H : ℝ) (x : RealSL n) :
    vectorCount H x = ∑' z : Fin n → ℤ, if ‖vectorAt x z‖ ≤ H then 1 else 0 := by
  classical
  have h := tsum_subtype (shortVectors x H) (fun _ => (1:ℝ≥0∞))
  rw [ENNReal.tsum_one,ENat.card_eq_coe_natCard,ENat.toENNReal_coe] at h
  refine h.trans (tsum_congr fun z => ?_)
  by_cases hz : ‖vectorAt x z‖ ≤ H
  · rw [Set.indicator_of_mem (show z ∈ shortVectors x H from hz),if_pos hz]
  · rw [Set.indicator_of_notMem (show z ∉ shortVectors x H from hz),if_neg hz]

theorem continuous_vectorAt (z : Fin n → ℤ) : Continuous (fun x : RealSL n => vectorAt x z) :=
  (frame_continuous.comp continuous_inv).clm_apply continuous_const

theorem measurable_vectorCount (H : ℝ) :
    Measurable (vectorCount H : RealSL n → ℝ≥0∞) := by
  simp_rw [show (vectorCount H : RealSL n → ℝ≥0∞) =
    (fun x => ∑' z : Fin n → ℤ, if ‖vectorAt x z‖ ≤ H then (1 : ℝ≥0∞) else 0) from
      funext (vectorCount_eq_tsum H)]
  refine Measurable.tsum fun z => ?_
  exact Measurable.ite
    (measurableSet_le (continuous_vectorAt z).norm.measurable measurable_const)
    measurable_const measurable_const

end LottTheorems.Simplex.Kim
