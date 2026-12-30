import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Uniform distortion of sublattice determinants, Appendix B.2
The determinant of a rank-r lattice is the square root of the Gram
determinant of a basis. The corresponding exterior product has precisely
this norm. Compact families of coordinate transformations distort every
such determinant by one constant per rank, independently of the basis.
-/
namespace LottTheorems.Simplex
noncomputable section
open scoped RealInnerProductSpace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Euclidean r-volume of a parallelepiped, including dependent vectors. -/
def gramVolume {r : ℕ} (x : Fin r → E) : ℝ := Real.sqrt (Matrix.gram ℝ x).det

theorem norm_wedge_eq_gramVolume {r : ℕ} (x : Fin r → E) :
    ‖exteriorPower.ιMulti ℝ r x‖ = gramVolume x := by
  have he : ‖exteriorPower.ιMulti ℝ r x‖^2 = (Matrix.gram ℝ x).det :=
    (real_inner_self_eq_norm_sq _).symm.trans (exteriorPower.inner_ιMulti_self x)
  rw [gramVolume, ← he, Real.sqrt_sq (norm_nonneg _)]

theorem continuous_mapped_gramVolume {r : ℕ} (x : Fin r → E) :
    Continuous (fun g : E →L[ℝ] E => gramVolume (fun i => g (x i))) := by
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun g : E →L[ℝ] E => inner ℝ (g (x i)) (g (x j)))
  fun_prop

/-- The determinant distortion constant on any compact collection of real linear
maps exists uniformly for all rank-r generating tuples. -/
theorem compact_gramVolume_distortion (r : ℕ) {W : Set (E →L[ℝ] E)} (hW : IsCompact W) :
    ∃ C > (0:ℝ), ∀ g ∈ W, ∀ x : Fin r → E, gramVolume (fun i => g (x i)) ≤ C*gramVolume x := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let B := b.exteriorPower r
  let T (g : E →L[ℝ] E) := exteriorPower.map r g.toLinearMap
  have hex (i) : ∃ x : Fin r → E, B i = exteriorPower.ιMulti ℝ r x := by
    change ∃ x : Fin r → E, b.exteriorPower r i = exteriorPower.ιMulti ℝ r x
    rw [← (b.exteriorPower r).coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]
    exact ⟨_,rfl⟩
  have hcont (i) : Continuous (fun g : E →L[ℝ] E => ‖T g (B i)‖) := by
    obtain ⟨x,hx⟩ := hex i
    simp only [hx,T,exteriorPower.map_apply_ιMulti,norm_wedge_eq_gramVolume]
    exact continuous_mapped_gramVolume x
  have hsum : Continuous (fun g : E →L[ℝ] E => ∑ i, ‖T g (B i)‖) :=
    continuous_finsetSum _ (fun i _ => hcont i)
  obtain ⟨M,hM⟩ := hW.bddAbove_image hsum.continuousOn
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro g hg x
  let v := exteriorPower.ιMulti ℝ r x
  have hcoord (i) : ‖B.repr v i‖ ≤ ‖v‖ := by
    rw [OrthonormalBasis.repr_apply_apply]
    simpa using norm_inner_le_norm (𝕜 := ℝ) (B i) v
  have hnorm : ‖T g v‖ ≤ ‖v‖ * ∑ i, ‖T g (B i)‖ := by
    conv_lhs => rw [← B.sum_repr v, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
  have hm : ∑ i, ‖T g (B i)‖ ≤ max 1 M :=
    (hM (Set.mem_image_of_mem _ hg)).trans (le_max_right _ _)
  calc
    _ = ‖T g v‖ := by simp only [T, v, exteriorPower.map_apply_ιMulti, norm_wedge_eq_gramVolume]; rfl
    _ ≤ _ := hnorm.trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    _ = _ := by simp only [v, norm_wedge_eq_gramVolume]; ring

end
end LottTheorems.Simplex
