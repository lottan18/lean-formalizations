import LottTheorems.Simplex.KimInteger

/-! The Gram matrix in the basis compatible with the quotient. Multiplication
by a determinant-one matrix removes the off-diagonal columns. -/
open Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rect_gram_det (A : Sq r ℝ) (C : Matrix (Fin r) ι ℝ)
    (D : Matrix (Fin s) ι ℝ) (hA : IsUnit A.det) :
    ((fromBlocks A C 0 D)ᵀ * (fromBlocks A C 0 D)).det =
      A.det ^ 2 * (Dᵀ * D).det := by
  let T := fromBlocks (1 : Sq r ℝ) (A⁻¹*C) 0 (1 : Matrix ι ι ℝ)
  let M := fromBlocks A (0 : Matrix (Fin r) ι ℝ) 0 D
  have ht : T.det = 1 := by simp [T,det_fromBlocks_zero₂₁]
  have hm : fromBlocks A C 0 D = M * T := by
    simp only [M,T,fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,
      add_zero,zero_add,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hA,Matrix.one_mul]
  have hh : (Mᵀ * M).det = A.det ^ 2 * (Dᵀ * D).det := by
    simp only [M,fromBlocks_transpose,transpose_zero,fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,det_fromBlocks_zero₂₁,
      Matrix.det_mul,det_transpose,sq]
  rw [hm,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Tᵀ,
    Matrix.det_mul,Matrix.det_mul,det_transpose,ht,one_mul,mul_one,hh]

theorem gram_columns {κ : Type} (v : κ → Ambient r) :
    Matrix.gram ℝ v =
      (Matrix.of fun i j => v j i)ᵀ * (Matrix.of fun i j => v j i) := by
  ext i j
  simp [Matrix.gram_apply,Matrix.mul_apply,PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem gram_split {κ : Type} (v : κ → Ambient (r+s)) :
    let M : Matrix (Fin r ⊕ Fin s) κ ℝ :=
      Matrix.of fun i j => v j (finSumFinEquiv i)
    Matrix.gram ℝ v = Mᵀ * M := by
  intro M
  rw [gram_columns]
  ext i j
  simp only [M,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
  exact (Equiv.sum_comp finSumFinEquiv (fun a => v i a * v j a)).symm

end LottTheorems.Simplex.Kim
end
