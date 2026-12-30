import LottTheorems.Simplex.CutTensor

/-! Tensor powers of the actual product kernel indexed by spatial
coordinates (Lemma 6.2). -/

noncomputable section
open scoped Classical
open Finset Fintype

namespace LottTheorems.Simplex

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem cutL2_reindex (e : I ≃ X) (f : X → ℂ) : cutL2 (f ∘ e) = cutL2 f := by
  apply (sq_eq_sq₀ (cutL2_nonneg _) (cutL2_nonneg _)).mp
  simp only [cutL2_sq, Function.comp_apply]
  exact e.sum_comp (fun x => ‖f x‖ ^ 2)

private theorem cutOpNorm_reindex_le (e : I ≃ X) (d : J ≃ Y) (A : Matrix X Y ℂ) :
    cutOpNorm (fun i j => A (e i) (d j) : Matrix I J ℂ) ≤ cutOpNorm A := by
  refine cutOpNorm_le (fun i j => A (e i) (d j) : Matrix I J ℂ) (cutOpNorm_nonneg A) fun f => ?_
  have h : Matrix.mulVec (fun i j => A (e i) (d j)) f = (A.mulVec (f ∘ d.symm)) ∘ e := by
    funext i
    change (∑ j : J, A (e i) (d j) * f j) = ∑ y : Y, A (e i) y * f (d.symm y)
    exact Fintype.sum_equiv d (fun j => A (e i) (d j) * f j)
      (fun y => A (e i) y * f (d.symm y)) (fun j => by rw [d.symm_apply_apply])
  rw [h, cutL2_reindex]
  exact (cutL2_mulVec_le A (f ∘ d.symm)).trans_eq
    (congrArg (fun t => cutOpNorm A * t) (cutL2_reindex d.symm f))

theorem cutOpNorm_reindex (e : I ≃ X) (d : J ≃ Y) (A : Matrix X Y ℂ) :
    cutOpNorm (fun i j => A (e i) (d j) : Matrix I J ℂ) = cutOpNorm A := by
  refine le_antisymm (cutOpNorm_reindex_le e d A) ?_
  simpa only [Equiv.apply_symm_apply] using
    cutOpNorm_reindex_le e.symm d.symm (fun i j => A (e i) (d j) : Matrix I J ℂ)

/-- After grouping by spatial coordinate, the entries of the d-dimensional
cut kernel are the coordinatewise products of the one-dimensional entries. -/
def cutPower (d : ℕ) (A : Matrix X Y ℂ) : Matrix (Fin d → X) (Fin d → Y) ℂ :=
  fun x y => ∏ k, A (x k) (y k)

private lemma cutL2_unique (Z : Type*) [Fintype Z] [Unique Z] (f : Z → ℂ) :
    cutL2 f = ‖f default‖ := by
  apply (sq_eq_sq₀ (cutL2_nonneg _) (norm_nonneg _)).mp
  simp [cutL2_sq]

theorem cutOpNorm_power (d : ℕ) (A : Matrix X Y ℂ) :
    cutOpNorm (cutPower d A) = cutOpNorm A ^ d := by
  induction d with
  | zero =>
    rw [pow_zero]
    have he (f : (Fin 0 → Y) → ℂ) : cutL2 ((cutPower 0 A).mulVec f) = cutL2 f := by
      rw [cutL2_unique, cutL2_unique]
      simp [Matrix.mulVec, dotProduct, cutPower]
    apply le_antisymm
    · exact cutOpNorm_le _ zero_le_one fun f => by simp [he]
    · have h := cutL2_mulVec_le (cutPower 0 A) (fun _ => 1)
      simpa [he, cutL2_unique] using h
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d+1) => X)).symm
    let f := (Fin.consEquiv (fun _ : Fin (d+1) => Y)).symm
    have h : cutPower (d+1) A = (fun x y => cutTensor A (cutPower d A) (e x) (f y)) := by
      funext x y
      exact Fin.prod_univ_succ _
    rw [h, cutOpNorm_reindex, cutOpNorm_tensor, ih, pow_succ']
    
end LottTheorems.Simplex
