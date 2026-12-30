import LottTheorems.Simplex.CutTensor

/-! Schur's block estimate and the reduction to a single crossing edge (§6.3). -/

noncomputable section
open scoped Classical
open Finset Fintype WithLp

namespace LottTheorems.Simplex

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem cutL2_sum (v : J → X → ℂ) :
    cutL2 (fun x => ∑ j, v j x) ≤ ∑ j, cutL2 (v j) := by
  have he : toLp 2 (fun x => ∑ j, v j x) = ∑ j, (toLp 2 (v j) : EuclideanSpace ℂ X) := by
    ext x
    simp
  unfold cutL2
  rw [he]
  exact norm_sum_le _ _

/-- Multiplication by unit-modulus row and column factors preserves the
ℓ² norm bound for a block. -/
theorem cutOpNorm_phase_le (A : Matrix X Y ℂ) (u : X → ℂ) (v : Y → ℂ)
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ y, ‖v y‖ = 1) :
    cutOpNorm (fun x y => u x * A x y * v y : Matrix X Y ℂ) ≤ cutOpNorm A := by
  refine cutOpNorm_le _ (cutOpNorm_nonneg _) fun f => ?_
  have he : Matrix.mulVec (fun x y => u x * A x y * v y) f =
      fun x => u x * A.mulVec (fun y => v y * f y) x := by
    funext x
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [he, cutL2_phase _ _ hu]
  simpa only [cutL2_phase _ _ hv] using cutL2_mulVec_le A (fun y => v y * f y)

/-- The rectangular block estimate: an array of I × J blocks, each of
ℓ² operator norm at most C, has norm at most √(|I||J|) C. -/
theorem cutOpNorm_blocks_le (A : Matrix (I × X) (J × Y) ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j, cutOpNorm (fun x y => A (i,x) (j,y) : Matrix X Y ℂ) ≤ C) :
    cutOpNorm A ≤ Real.sqrt ((Fintype.card I : ℝ) * Fintype.card J) * C := by
  refine cutOpNorm_le _ (mul_nonneg (Real.sqrt_nonneg _) hC) fun f => ?_
  let f' (j : J) (y : Y) := f (j,y)
  let B (i : I) (j : J) : Matrix X Y ℂ := fun x y => A (i,x) (j,y)
  have hrow (i : I) : cutL2 (fun x => A.mulVec f (i,x)) ≤ C * ∑ j, cutL2 (f' j) := by
    have he : (fun x => A.mulVec f (i,x)) =
        fun x => ∑ j, (B i j).mulVec (f' j) x := by
      funext x
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, B, f']
    rw [he]
    calc
      _ ≤ ∑ j, cutL2 ((B i j).mulVec (f' j)) := cutL2_sum _
      _ ≤ ∑ j, C * cutL2 (f' j) := Finset.sum_le_sum fun j _ =>
        (cutL2_mulVec_le (B i j) _).trans (mul_le_mul_of_nonneg_right (h i j) (cutL2_nonneg _))
      _ = _ := (Finset.mul_sum ..).symm
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ))
    (fun j => cutL2 (f' j))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  apply (sq_le_sq₀ (cutL2_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) (cutL2_nonneg _))).mp
  calc
    _ = ∑ i, cutL2 (fun x => A.mulVec f (i,x)) ^ 2 := cutL2_prod_sq _
    _ ≤ ∑ _i : I, (C * ∑ j, cutL2 (f' j)) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (cutL2_nonneg _) (hrow i) 2
    _ = (Fintype.card I : ℝ) * C ^ 2 * (∑ j, cutL2 (f' j)) ^ 2 := by
      simp [mul_pow, mul_assoc]
    _ ≤ (Fintype.card I : ℝ) * C ^ 2 * (Fintype.card J * ∑ j, cutL2 (f' j) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, cutL2_prod_sq f, Real.sq_sqrt (by positivity)]
      dsimp [f']
      ring

/-- If every frozen block has the same crossing-edge matrix up to phases,
Schur's estimate gives the one-edge reduction of Lemma 6.3. -/
theorem cutOpNorm_one_edge_le (E : Matrix X Y ℂ)
    (u : I → J → X → ℂ) (v : I → J → Y → ℂ)
    (hu : ∀ i j x, ‖u i j x‖ = 1) (hv : ∀ i j y, ‖v i j y‖ = 1) :
    cutOpNorm (fun p q => u p.1 q.1 p.2 * E p.2 q.2 * v p.1 q.1 q.2 :
        Matrix (I × X) (J × Y) ℂ) ≤
      Real.sqrt ((Fintype.card I : ℝ) * Fintype.card J) * cutOpNorm E :=
  cutOpNorm_blocks_le _ _ (cutOpNorm_nonneg _) fun i j =>
    cutOpNorm_phase_le E (u i j) (v i j) (hu i j) (hv i j)

end LottTheorems.Simplex
