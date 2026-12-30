import LottTheorems.Simplex.KimNormalizationFrameCount

/-! # The covolume-one lattice of a frame

Use the integer lattice pulled back under the coordinate map for
the inverse frame. The pullback is a discrete full lattice and the
frame has determinant one. -/

noncomputable section
open MeasureTheory Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

def vectorAt (x : RealSL n) : (Fin n → ℤ) →ₗ[ℤ] Ambient n :=
  ((inverseFrame x).toLinearMap.restrictScalars ℤ).comp (integerEmbedding n)

theorem vectorAt_injective (x : RealSL n) : Function.Injective (vectorAt x) :=
  (inverseFrame x).injective.comp (integerEmbedding_injective n)

def gridCoordinates (x : RealSL n) : Ambient n ≃L[ℝ] (Fin n → ℝ) :=
  (inverseFrame x).symm.trans (EuclideanSpace.equiv _ ℝ)

theorem gridCoordinates_preserving (x : RealSL n) : MeasurePreserving (gridCoordinates x) := by
  have h : MeasurePreserving (inverseFrame x).symm := by
    refine ⟨(inverseFrame x).symm.continuous.measurable,?_⟩
    ext A hA
    rw [Measure.map_apply (inverseFrame x).symm.continuous.measurable hA,
      Measure.addHaar_preimage_continuousLinearEquiv,ContinuousLinearEquiv.symm_symm,
      inverseFrame_det_one,abs_one,ENNReal.ofReal_one,one_mul]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp h

abbrev stdGrid (n : ℕ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

def frameGrid (x : RealSL n) : Submodule ℤ (Ambient n) :=
  ZLattice.comap ℝ (stdGrid n) (gridCoordinates x).toLinearMap

instance (x : RealSL n) : DiscreteTopology (frameGrid x) := by
  unfold frameGrid
  infer_instance

instance (x : RealSL n) : IsZLattice ℝ (frameGrid x) := by
  unfold frameGrid
  infer_instance

theorem frameGrid_covolume (x : RealSL n) : ZLattice.covolume (frameGrid x) = 1 := by
  let b := (Pi.basisFun ℝ (Fin n)).restrictScalars ℤ
  have hb : Matrix.of ((↑) ∘ b : Fin n → Fin n → ℝ) = 1 := by
    ext i j
    simp [b,Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [frameGrid,ZLattice.covolume_comap _ volume volume (gridCoordinates_preserving x),
    ZLattice.covolume_eq_det _ b,hb,Matrix.det_one,abs_one]

theorem mem_frameGrid (x : RealSL n) (v : Ambient n) :
    v ∈ frameGrid x ↔ ∃ z : Fin n → ℤ, inverseFrame x (integerEmbedding n z) = v := by
  change (gridCoordinates x) v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) ↔ _
  rw [Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr]
  constructor
  · intro hv
    choose z hz using hv
    refine ⟨z,(inverseFrame x).symm.injective ?_⟩
    rw [ContinuousLinearEquiv.symm_apply_apply]
    ext i
    exact hz i
  · rintro ⟨z,rfl⟩ i
    refine ⟨z i,?_⟩
    change (z i : ℝ) = (inverseFrame x).symm (inverseFrame x (integerEmbedding n z)) i
    rw [ContinuousLinearEquiv.symm_apply_apply,integerEmbedding_apply]

end LottTheorems.Simplex.Kim
