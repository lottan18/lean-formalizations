import LottTheorems.Simplex.CutComplete
import LottTheorems.Simplex.CutPower
import LottTheorems.Simplex.CutWeighted
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Tensor factorization of the lifted major-arc operator in §8.2.
The physical variables carry counting measure, and each residue variable
carries normalized counting measure. -/

namespace LottTheorems.Simplex
noncomputable section
open Fintype Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Each record with residue variable in I has mass 1/|I|. -/
def cutResidueMass (X I : Type*) [Fintype I] : X × I → NNReal :=
  fun _ => (Fintype.card I : NNReal)⁻¹

/-- Normalization divides the complete tensor factor by the geometric mean
of its row and column cardinalities, leaving the physical operator norm. -/
theorem weighted_hybrid_cut_norm (A : Matrix X Y ℂ) (B : Matrix I J ℂ) :
    cutOpNorm (weightedCutKernel (cutResidueMass X I) (cutResidueMass Y J) (cutTensor A B)) =
      cutOpNorm A * normalizedCutOpNorm B := by
  let u : ℝ := Real.sqrt (Fintype.card I : ℝ)
  let v : ℝ := Real.sqrt (Fintype.card J : ℝ)
  have h : weightedCutKernel (cutResidueMass X I) (cutResidueMass Y J) (cutTensor A B) =
      (((u * v)⁻¹ : ℝ) : ℂ) • cutTensor A B := by
    ext x y
    simp [weightedCutKernel, cutResidueMass, u, v, Real.sqrt_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [h]
  change ‖(((u*v)⁻¹ : ℝ) : ℂ) • cutTensor A B‖ = _
  rw [norm_smul]
  change ‖(((u*v)⁻¹ : ℝ) : ℂ)‖ * cutOpNorm (cutTensor A B) = _
  rw [cutOpNorm_tensor, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    dsimp [u,v]; positivity), normalizedCutOpNorm, Real.sqrt_mul (Nat.cast_nonneg _)]
  change (u*v)⁻¹ * (cutOpNorm A * cutOpNorm B) = cutOpNorm A * (cutOpNorm B / (u*v))
  ring

set_option maxHeartbeats 800000 in
/-- The factor multiplying the product of input norms in the major-arc cut
reduction. The factor for physical coordinates is the d-th power of the
one-coordinate norm, and the residue factor is the negative image moment. -/
theorem hybrid_cut_norm (A : Matrix X Y ℂ) (d : ℕ) {q : ℕ} [NeZero q]
    {S T : Type*} [Fintype S] [Fintype T] (M : Matrix S T (ZMod q)) :
    let B : Matrix (Fin d × S → ZMod q) (Fin d → T → ZMod q) ℂ :=
      fun x y => dotChar (completeCutCoordMap (Fin d) (-M) y) x
    cutOpNorm (weightedCutKernel (cutResidueMass _ _) (cutResidueMass _ _)
      (cutTensor (cutPower d A) B)) =
      cutOpNorm A^d * (matrixImageCard M : ℝ)^(-(d : ℝ)/2) := by
  intro B
  rw [weighted_hybrid_cut_norm (cutPower d A) B, cutOpNorm_power]
  have h := completeCutNorm_dim (Fin d) M
  rw [Fintype.card_fin] at h
  apply congrArg (fun x => cutOpNorm A ^ d * x)
  convert! h using 2

end
end LottTheorems.Simplex
