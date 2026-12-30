import LottTheorems.Simplex.Cut

/-! The Hilbert–Schmidt bound used for the normalization preceding Lemma 6.2. -/

noncomputable section
open scoped Classical
open Finset Fintype

namespace LottTheorems.Simplex

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The squared ℓ² operator norm is bounded by the sum of the squared
absolute values of the matrix entries. -/
theorem cutOpNorm_sq_le_sum_entries (K : Matrix X Y ℂ) :
    cutOpNorm K ^ 2 ≤ ∑ x, ∑ y, ‖K x y‖ ^ 2 := by
  let H := ∑ x, ∑ y, ‖K x y‖ ^ 2
  have hH : 0 ≤ H := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have bound (f : Y → ℂ) (x : X) :
      ‖K.mulVec f x‖ ^ 2 ≤ (∑ y, ‖K x y‖ ^ 2) * cutL2 f ^ 2 := by
    rw [cutL2_sq]
    calc
      _ ≤ (∑ y, ‖K x y‖ * ‖f y‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [Matrix.mulVec, dotProduct, norm_mul] using norm_sum_le Finset.univ (fun y => K x y * f y)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hh : cutOpNorm K ≤ Real.sqrt H := by
    refine cutOpNorm_le K (Real.sqrt_nonneg _) fun f => ?_
    apply (sq_le_sq₀ (cutL2_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (cutL2_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hH, cutL2_sq (K.mulVec f)]
    exact (Finset.sum_le_sum fun x _ => bound f x).trans_eq (Finset.sum_mul ..).symm
  exact (pow_le_pow_left₀ (cutOpNorm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hH)

/-- The unnormalized bound √(|X||Y|) for a unit-modulus cut kernel. -/
theorem cutOpNorm_le_sqrt_card (K : Matrix X Y ℂ) (hK : ∀ x y, ‖K x y‖ = 1) :
    cutOpNorm K ≤ Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y) := by
  apply (sq_le_sq₀ (cutOpNorm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  simpa [hK] using cutOpNorm_sq_le_sum_entries K

end LottTheorems.Simplex
