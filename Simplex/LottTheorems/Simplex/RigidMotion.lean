import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The last sentence of Appendix A: equal finite distance matrices in the
same real Euclidean space are related by a translation and an orthogonal map. -/
namespace LottTheorems.Simplex
open scoped InnerProductSpace
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Equal Gram data give an ambient orthogonal map, including when the span is proper. -/
theorem orthogonal_of_inner_eq (v w : ι → V)
    (h : ∀ i j, ⟪v i,v j⟫_ℝ = ⟪w i,w j⟫_ℝ) :
    ∃ U : V ≃ₗᵢ[ℝ] V, ∀ i, U (v i) = w i := by
  classical
  let f := Finsupp.linearCombination ℝ v
  let g := Finsupp.linearCombination ℝ w
  have hn (a : ι →₀ ℝ) : ‖f a‖ = ‖g a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [f,g,Finsupp.linearCombination_apply,Finsupp.sum, sum_inner,inner_sum,
      real_inner_smul_left, real_inner_smul_right,h]
  have hker : LinearMap.ker f ≤ LinearMap.ker g := by
    intro a ha
    change f a = 0 at ha
    change g a = 0
    apply norm_eq_zero.mp
    rw [← hn, ha, norm_zero]
  let L := ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hL (a : ι →₀ ℝ) : L ⟨f a, LinearMap.mem_range_self f a⟩ = g a := by
    simp [L]
  let I : LinearMap.range f →ₗᵢ[ℝ] V := { L with
    norm_map' := by
      rintro ⟨z,a,rfl⟩
      exact (hL a).symm ▸ (hn a).symm }
  let U := I.extend.toLinearIsometryEquiv rfl
  refine ⟨U, fun i => ?_⟩
  let a := Finsupp.single i (1:ℝ)
  have hv : f a = v i := by simp [f,a]
  have hw : g a = w i := by simp [g,a]
  rw [← hv, ← hw]
  change I.extend (⟨f a,LinearMap.mem_range_self f a⟩ : LinearMap.range f) = g a
  rw [LinearIsometry.extend_apply]
  exact hL a

/-- Pairwise distances determine a configuration up to an ambient Euclidean isometry. -/
theorem rigidMotion_of_dist_eq (v w : ι → V) (i₀ : ι)
    (h : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    ∃ x : V, ∃ U : V ≃ₗᵢ[ℝ] V, ∀ i, x + U (v i) = w i := by
  let a i := v i - v i₀
  let b i := w i - w i₀
  have hn (i) : ‖a i‖ = ‖b i‖ := by simpa [a,b,dist_eq_norm] using h i i₀
  have hn' (i j) : ‖a i - a j‖ = ‖b i - b j‖ := by
    simpa [a,b,sub_sub_sub_cancel_right,dist_eq_norm] using h i j
  have hg (i j) : ⟪a i,a j⟫_ℝ = ⟪b i,b j⟫_ℝ := by
    have h1 := norm_sub_sq_real (a i) (a j)
    rw [hn', hn, hn] at h1
    linarith [norm_sub_sq_real (b i) (b j)]
  obtain ⟨U,hU⟩ := orthogonal_of_inner_eq a b hg
  refine ⟨w i₀-U (v i₀),U,fun i => ?_⟩
  have he := hU i
  change U (v i-v i₀) = w i - w i₀ at he
  rw [map_sub] at he
  calc
    w i₀ - U (v i₀) + U (v i) = (U (v i) - U (v i₀)) + w i₀ := by abel
    _ = w i := by rw [he, sub_add_cancel]

end
end LottTheorems.Simplex
