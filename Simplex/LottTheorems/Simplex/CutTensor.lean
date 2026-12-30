import LottTheorems.Simplex.Cut

/-! Tensorization and the rectangular block estimate for finite cut operators. -/

noncomputable section
open scoped Classical
open Finset Fintype WithLp

namespace LottTheorems.Simplex

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem cutL2_prod_sq (f : X × I → ℂ) :
    cutL2 f ^ 2 = ∑ x, cutL2 (fun i => f (x,i)) ^ 2 := by
  simp [cutL2_sq, Fintype.sum_prod_type]

theorem cutL2_tensor (f : X → ℂ) (g : I → ℂ) :
    cutL2 (fun p : X × I => f p.1 * g p.2) = cutL2 f * cutL2 g := by
  apply (sq_eq_sq₀ (cutL2_nonneg _) (mul_nonneg (cutL2_nonneg _) (cutL2_nonneg _))).mp
  simp [mul_pow, cutL2_sq, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Entrywise Kronecker product indexed by the two vertex spaces. -/
def cutTensor (A : Matrix X Y ℂ) (B : Matrix I J ℂ) : Matrix (X × I) (Y × J) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

omit [Fintype X] [Fintype I] in
theorem cutTensor_pure (A : Matrix X Y ℂ) (B : Matrix I J ℂ) (f : Y → ℂ) (g : J → ℂ) :
    (cutTensor A B).mulVec (fun p => f p.1 * g p.2) =
      fun p => A.mulVec f p.1 * B.mulVec g p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, cutTensor, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cutTensor_mulVec_sq_le (A : Matrix X Y ℂ) (B : Matrix I J ℂ)
    (f : Y × J → ℂ) : cutL2 ((cutTensor A B).mulVec f) ^ 2 ≤
      (cutOpNorm A * cutOpNorm B) ^ 2 * cutL2 f ^ 2 := by
  let h (y : Y) := B.mulVec (fun j => f (y,j))
  have he (x : X) (i : I) : (cutTensor A B).mulVec f (x,i) = A.mulVec (fun y => h y i) x := by
    simp only [cutTensor, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, h, Finset.mul_sum,
      mul_assoc]
  calc
    cutL2 ((cutTensor A B).mulVec f) ^ 2 = ∑ i, cutL2 (A.mulVec (fun y => h y i)) ^ 2 := by
      simp only [cutL2_sq, Fintype.sum_prod_type, he]
      exact Finset.sum_comm
    _ ≤ ∑ i, cutOpNorm A ^ 2 * cutL2 (fun y => h y i) ^ 2 :=
      Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (cutL2_nonneg _)
        (cutL2_mulVec_le _ _) 2).trans_eq (mul_pow ..)
    _ = cutOpNorm A ^ 2 * ∑ y, cutL2 (h y) ^ 2 := by
      rw [← Finset.mul_sum]
      simp only [cutL2_sq]
      rw [Finset.sum_comm]
    _ ≤ cutOpNorm A ^ 2 * ∑ y, cutOpNorm B ^ 2 * cutL2 (fun j => f (y,j)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (cutL2_nonneg _)
        (cutL2_mulVec_le B _) 2).trans_eq (mul_pow ..)
    _ = _ := by rw [← Finset.mul_sum, ← cutL2_prod_sq, mul_pow, mul_assoc]

/-- The ℓ² operator norm is multiplicative under rectangular Kronecker
products. No nonemptiness or nonsingularity assumption is needed. -/
theorem cutOpNorm_tensor (A : Matrix X Y ℂ) (B : Matrix I J ℂ) :
    cutOpNorm (cutTensor A B) = cutOpNorm A * cutOpNorm B := by
  let C := cutOpNorm (cutTensor A B)
  have hC : 0 ≤ C := cutOpNorm_nonneg _
  have hA := cutOpNorm_nonneg A
  have hB := cutOpNorm_nonneg B
  apply le_antisymm
  · refine cutOpNorm_le _ (mul_nonneg hA hB) fun f => ?_
    apply (sq_le_sq₀ (cutL2_nonneg _) (mul_nonneg (mul_nonneg hA hB) (cutL2_nonneg _))).mp
    rw [mul_pow]
    exact cutTensor_mulVec_sq_le A B f
  change cutOpNorm A * cutOpNorm B ≤ C
  rcases hA.eq_or_lt with hA0 | hApos
  · simpa [← hA0] using hC
  rw [mul_comm, ← le_div_iff₀ hApos]
  apply cutOpNorm_le B (div_nonneg hC hA)
  intro g
  rcases (cutL2_nonneg (B.mulVec g)).eq_or_lt with h0 | hg
  · rw [← h0]
    exact mul_nonneg (div_nonneg hC hA) (cutL2_nonneg _)
  have hAg : cutOpNorm A ≤ C * cutL2 g / cutL2 (B.mulVec g) := by
    apply cutOpNorm_le _ (div_nonneg (mul_nonneg hC (cutL2_nonneg _)) hg.le)
    intro f
    have h := cutL2_mulVec_le (cutTensor A B) (fun p => f p.1 * g p.2)
    rw [cutTensor_pure, cutL2_tensor, cutL2_tensor] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    simpa only [C, mul_assoc, mul_comm, mul_left_comm] using h
  rw [le_div_iff₀ hg] at hAg
  rw [div_mul_eq_mul_div, le_div_iff₀ hApos, mul_comm]
  exact hAg

end LottTheorems.Simplex
