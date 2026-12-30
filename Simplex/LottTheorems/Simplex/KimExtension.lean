import LottTheorems.Simplex.KimRotation
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Extensions of isometries to determinant-one frames. A reflection in
the orthogonal complement fixes the prescribed subspace pointwise. -/
open Module Submodule SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open scoped InnerProductSpace
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {n : ℕ} {W : Submodule ℝ (Ambient n)}

theorem special_extension (hW : W ≠ ⊤) (l : W →ₗᵢ[ℝ] Ambient n) :
    ∃ q : Ambient n →ₗᵢ[ℝ] Ambient n, q.toLinearMap.det = 1 ∧ ∀ w : W, q w = l w := by
  have h : |l.extend.toLinearMap.det| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det, LinearIsometry.normDet_eq_one]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h | h
  · exact ⟨l.extend,h,l.extend_apply⟩
  obtain ⟨v,hv,hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Wᗮ ≠ ⊥ from mt Submodule.orthogonal_eq_bot_iff.mp hW)
  let H := (ℝ ∙ v)ᗮ
  refine ⟨l.extend.comp H.reflection.toLinearIsometry, ?_, ?_⟩
  · change LinearMap.det (l.extend.toLinearMap.comp H.reflection.toLinearMap) = 1
    rw [LinearMap.det_comp, h, Submodule.det_reflection]
    have hdim : finrank ℝ Hᗮ = 1 :=
      (congrArg (fun U : Submodule ℝ (Ambient n) => finrank ℝ U)
        (Submodule.orthogonal_orthogonal (K := ℝ ∙ v))).trans (finrank_span_singleton hv₀)
    rw [hdim, pow_one, neg_mul_neg, one_mul]
  · intro w
    have hw : (w : Ambient n) ∈ H :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hv w w.property)
    change l.extend (H.reflection w) = l w
    rw [Submodule.reflection_mem_subspace_eq_self hw, l.extend_apply]

theorem exists_rotation (hW : W ≠ ⊤) (l : W →ₗᵢ[ℝ] Ambient n) :
    ∃ k : rotation n, ∀ w : W, frame k.val w = l w := by
  obtain ⟨q,hq,hl⟩ := special_extension hW l
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm q.toLinearMap
  have ha : Matrix.toEuclideanLin A = q.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hd : A.det = 1 := by
    rw [← ha, Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin] at hq
    exact hq
  let g : RealSL n := ⟨A,hd⟩
  have he (x : Ambient n) : frame g x = q x := LinearMap.congr_fun ha x
  exact ⟨⟨g,fun x => (congrArg norm (he x)).trans (q.norm_map _)⟩,
    fun w => (he w).trans (hl w)⟩

end LottTheorems.Simplex.Kim
end
