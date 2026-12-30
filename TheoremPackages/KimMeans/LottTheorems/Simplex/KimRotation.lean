import LottTheorems.Simplex.KimProduct
import LottTheorems.Simplex.KimHeight

/-! The compact subgroup for Kim's integration formula.
The inverse-frame parametrization makes its action on the right. -/
open MeasureTheory Set Module Topology SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

def rotation (n : ℕ) : Subgroup (RealSL n) where
  carrier := {g | ∀ v, ‖frame g v‖ = ‖v‖}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro g h hg hh v
    change ∀ x, ‖frame g x‖ = ‖x‖ at hg
    rw [frame_mul, ContinuousLinearEquiv.trans_apply, hg]
    exact hh v
  inv_mem' := by
    intro g hg v
    rw [frame_inv, ← (hg ((frame g).symm v)), ContinuousLinearEquiv.apply_symm_apply]

theorem rotation_closed (n : ℕ) : IsClosed (rotation n : Set (RealSL n)) := by
  change IsClosed {g : RealSL n | ∀ v, ‖frame g v‖ = ‖v‖}
  simp only [setOf_forall]
  exact isClosed_iInter fun v =>
    isClosed_eq (frame_continuous.clm_apply (continuous_const (y := v))).norm continuous_const

theorem rotation_compact (n : ℕ) : IsCompact (rotation n : Set (RealSL n)) := by
  let e : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Ambient n →L[ℝ] Ambient n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hc : IsClosedEmbedding (fun g : RealSL n => (frame g).toContinuousLinearMap) :=
    e.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.comp
      Matrix.SpecialLinearGroup.isClosedEmbedding_val
  refine (hc.isCompact_preimage (isCompact_closedBall (0 : Ambient n →L[ℝ] Ambient n) 1)).of_isClosed_subset
    (rotation_closed n) ?_
  intro g hg
  change (frame g).toContinuousLinearMap ∈ Metric.closedBall 0 1
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
    le_of_eq ((hg v).trans (one_mul _).symm)

def rotationEquiv (k : rotation n) : Ambient n ≃ₗᵢ[ℝ] Ambient n where
  toLinearEquiv := (frame k.val).toLinearEquiv
  norm_map' := k.property

theorem height_right (L : Submodule ℤ (Fin n → ℤ)) (x : RealSL n) (k : rotation n) :
    kimHeight L (x * (k:RealSL n)⁻¹) = kimHeight L x := by
  let b := Module.finBasis ℤ L
  apply (sq_eq_sq₀ (transportedDet_nonneg _ _) (transportedDet_nonneg _ _)).mp
  rw [transportedDet_sq_gram _ _ b, transportedDet_sq_gram _ _ b]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.gram_apply, inverseFrame, mul_inv_rev, inv_inv, frame_mul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
  exact (rotationEquiv k).inner_map_map _ _

end LottTheorems.Simplex.Kim
end
