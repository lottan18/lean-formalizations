import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Group.Int.Units

/-! # Complementary Gram determinants for a unimodular change of basis
The algebraic step in Schmidt's determinant identity follows by taking the
determinants of two block triangular matrices. It works over any commutative
ring and covers index sets of size zero.
-/
namespace LottTheorems.Simplex
open Matrix
variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The complementary principal-minor identity for an inverse pair. -/
theorem complementary_principal_determinants
    (T Q : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : T*Q = 1) :
    T.toBlocks₁₁.det = T.det * Q.toBlocks₂₂.det := by
  have he : fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂ *
      fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ Q.toBlocks₂₂ =
      fromBlocks (1 : Matrix ι ι R) 0 0 (1 : Matrix κ κ R) := by
    simpa only [fromBlocks_toBlocks, fromBlocks_one] using h
  rw [fromBlocks_multiply, fromBlocks_inj] at he
  let B := fromBlocks (1 : Matrix ι ι R) Q.toBlocks₁₂ (0 : Matrix κ ι R) Q.toBlocks₂₂
  have hmul : T * B = fromBlocks T.toBlocks₁₁ (0 : Matrix ι κ R) T.toBlocks₂₁ (1 : Matrix κ κ R) := by
    conv_lhs => lhs; rw [← fromBlocks_toBlocks T]
    dsimp only [B]
    rw [fromBlocks_multiply]
    simp [he.2.1,he.2.2.2]
  have hd := congrArg Matrix.det hmul
  simpa only [Matrix.det_mul, B, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    det_one,one_mul,mul_one] using hd.symm

/-- The row Gram determinant of the first part of an integral basis equals
the row Gram determinant for the complementary part of its dual basis.
For the lower Gram block, the dual basis matrix is the transpose of Q. -/
theorem unimodular_complementary_gram
    (P Q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (hPQ : P*Q = 1) (hQP : Q*P = 1) :
    (P*P.transpose).toBlocks₁₁.det = (Q.transpose*Q).toBlocks₂₂.det := by
  have h₁ : P.transpose * Q.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hQP
  have hgram : (P*P.transpose)*(Q.transpose*Q) = 1 := by
    calc
      _ = P*(P.transpose*Q.transpose)*Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁, Matrix.mul_one, hPQ]
  have hunit : IsUnit P.det := IsUnit.of_mul_eq_one Q.det (by
    simpa only [← Matrix.det_mul, hPQ, Matrix.det_one])
  have hd : (P*P.transpose).det = 1 := by
    rcases Int.isUnit_iff.mp hunit with hp | hp <;> simp [Matrix.det_mul, hp]
  simpa only [hd,one_mul] using complementary_principal_determinants _ _ hgram

end LottTheorems.Simplex
