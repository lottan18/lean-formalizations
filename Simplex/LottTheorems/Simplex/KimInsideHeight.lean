import LottTheorems.Simplex.KimInsideEquiv
import LottTheorems.Simplex.KimLiftHeight

/-! The height of a sublattice of the first block. -/
open Matrix Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim.Inside
variable {r s a : ℕ}

theorem front_action (p : P r s) (x : Fin r → ℤ) :
    frame p.val (integerEmbedding _ (front r s x)) =
      frontReal r s (matrixOperator r (tl p) (integerEmbedding _ x)) := by
  apply (WithLp.linearEquiv 2 ℝ (Fin (r+s) → ℝ)).injective
  apply (splitVec r s ℝ).injective
  let z := WithLp.ofLp (matrixOperator r (tl p) (integerEmbedding _ x))
  change splitVec r s ℝ (WithLp.ofLp (frame p.val (integerEmbedding _ (front r s x)))) = splitVec r s ℝ ((splitVec r s ℝ).symm (z,0))
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · ext i
    change frame p.val (integerEmbedding _ (front r s x)) (Fin.castAdd s i) = z i
    rw [frame_leading,split_front]
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · ext i
    change frame p.val (integerEmbedding _ (front r s x)) (Fin.natAdd r i) = 0
    rw [frame_trailing,split_front]
    simp

theorem inner_front (x y : Ambient r) :
    inner ℝ (frontReal r s x) (frontReal r s y) = inner ℝ x y := by
  have he (u : Ambient r) : splitVec r s ℝ (WithLp.ofLp (frontReal r s u)) = (WithLp.ofLp u,0) :=
    (splitVec r s ℝ).apply_symm_apply _
  have hl (u : Ambient r) (i : Fin r) : frontReal r s u (Fin.castAdd s i) = u i :=
    congrArg (fun z => z.1 i) (he u)
  have hr (u : Ambient r) (j : Fin s) : frontReal r s u (Fin.natAdd r j) = 0 :=
    congrArg (fun z => z.2 j) (he u)
  rw [PiLp.inner_apply,Fin.sum_univ_add,PiLp.inner_apply]
  simp only [hl,hr,inner_zero_left,Finset.sum_const_zero,add_zero]

theorem front_height (p : P r s) (B : Submodule ℤ (Fin r → ℤ)) :
    kimHeight (B.map (front r s)) p.val = transportedDet (matrixOperator r (tl p⁻¹)) B := by
  let b := Module.finBasis ℤ B
  let e := Submodule.equivMapOfInjective (front r s) (front_inj r s) B
  apply (sq_eq_sq₀ (kimHeight_pos _ _).le (transportedDet_nonneg _ _)).mp
  unfold kimHeight
  rw [transportedDet_sq_gram _ _ (b.map e),transportedDet_sq_gram _ _ b]
  apply congrArg Matrix.det
  ext i j
  change inner ℝ
    (frame (p⁻¹).val (integerEmbedding _ (front r s (b i).val)))
    (frame (p⁻¹).val (integerEmbedding _ (front r s (b j).val))) = _
  rw [front_action,front_action,inner_front]
  rfl

end LottTheorems.Simplex.Kim.Inside
end
