import LottTheorems.Simplex.MajorKernel

/-! The lifted operator's norm with counting measure on both factors. -/
namespace LottTheorems.Simplex
open Finset CircleMethod
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

def majorLeftChart {K : ℕ} (C : BalancedCut K) (d P q : ℕ) :
    ((↥(cutSide C) → ↥(box d P)) × (Fin d × ↥(cutSide C) → ZMod q)) ≃
    ({i // i ∈ cutSide C} → MajorRecord d P q) where
  toFun := fun x i => (x.1 i, fun k => x.2 (k,i))
  invFun := fun y => (fun i => (y i).1, fun p => (y p.2).2 p.1)
  left_inv _ := rfl
  right_inv _ := rfl

def majorRightChart {K : ℕ} (C : BalancedCut K) (d P q : ℕ) :
    (({i // i ∉ cutSide C} → ↥(box d P)) × (Fin d → ↥((cutSide C)ᶜ) → ZMod q)) ≃
    ({i // i ∉ cutSide C} → MajorRecord d P q) where
  toFun := fun x i => (x.1 i, fun k => x.2 k ((majorRight C).symm i))
  invFun := fun y => (fun i => (y i).1, fun k i => (y (majorRight C i)).2 k)
  left_inv x := by ext <;> simp
  right_inv y := by funext i; simp

/-- The complete and physical kernels are independent factors. -/
theorem majorKernel_tensor {K q : ℕ} [NeZero q] (C : BalancedCut K) (P d : ℕ)
    (a : SimplexEdge K → ZMod q) (θ : SimplexEdge K → ℝ) :
    cutOpNorm (majorKernel C P d a θ) = cutOpNorm (minorBoxKernel C P d θ) *
      cutOpNorm (fun x y => dotChar (completeCutCoordMap (Fin d) (-(majorMatrix C a)) y) x :
        Matrix (Fin d × ↥(cutSide C) → ZMod q) (Fin d → ↥((cutSide C)ᶜ) → ZMod q) ℂ) := by
  let B : Matrix (Fin d × ↥(cutSide C) → ZMod q) (Fin d → ↥((cutSide C)ᶜ) → ZMod q) ℂ :=
    fun x y => dotChar (completeCutCoordMap (Fin d) (-(majorMatrix C a)) y) x
  refine Eq.trans ?_ (cutOpNorm_tensor (minorBoxKernel C P d θ) B)
  rw [← cutOpNorm_reindex (majorLeftChart C d P q) (majorRightChart C d P q)
    (majorKernel C P d a θ)]
  apply congrArg cutOpNorm
  funext x y
  exact congrArg (minorBoxKernel C P d θ x.1 y.1 * ·) (major_cross_phase C a x.2 y.2)

private theorem major_norm_change {X Y : Type*} {i i' : Fintype X} {j j' : Fintype Y}
    (A : Matrix X Y ℂ) {r : ℝ} (h : @normalizedCutOpNorm X Y i j A = r) :
    @normalizedCutOpNorm X Y i' j' A = r := by
  rw [show i' = i from Subsingleton.elim _ _, show j' = j from Subsingleton.elim _ _]
  exact h

/-- The residue factor contributes one half of the total volume. -/
theorem majorKernel_residue_norm {K q : ℕ} [NeZero q] (C : BalancedCut K) (d : ℕ)
    (a : SimplexEdge K → ZMod q) :
    cutOpNorm (fun x y => dotChar (completeCutCoordMap (Fin d) (-(majorMatrix C a)) y) x :
        Matrix (Fin d × ↥(cutSide C) → ZMod q) (Fin d → ↥((cutSide C)ᶜ) → ZMod q) ℂ) =
      (matrixImageCard (majorMatrix C a) : ℝ)^(-(d:ℝ)/2) * Real.sqrt ((q:ℝ)^d)^K := by
  have h := completeCutNorm_dim (Fin d) (majorMatrix C a)
  rw [Fintype.card_fin] at h
  have he : (Fintype.card (Fin d × ↥(cutSide C) → ZMod q):ℝ) *
      Fintype.card (Fin d → ↥((cutSide C)ᶜ) → ZMod q) = ((q:ℝ)^d)^K := by
    simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
      ZMod.card, Finset.card_compl, cutSide_card, Nat.cast_pow, ← pow_mul, ← pow_add]
    rw [mul_comm (K-K/2) d, ← mul_add, show K/2+(K-K/2) = K by omega]
  have hq := NeZero.pos q
  refine (div_eq_iff (by positivity)).mp ?_
  have hs : Real.sqrt ((q:ℝ)^d)^K = Real.sqrt (((q:ℝ)^d)^K) := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt ((q:ℝ)^d)^K by positivity), ← pow_mul, mul_comm K,
      pow_mul, Real.sq_sqrt (by positivity)]
  rw [hs, ← he]
  exact major_norm_change _ h

theorem major_kernel_scale {K q P : ℕ} [NeZero q] [NeZero P] (C : BalancedCut K) (d : ℕ)
    (a : SimplexEdge K → ZMod q) (β : UnitAddTorus (SimplexEdge K)) :
    cutOpNorm (majorKernel C P d a (fun e => edgeRepresentative (β e))) =
      (P:ℝ)^((K:ℝ)*d/2) * Real.sqrt ((q:ℝ)^d)^K *
       (minorNorm P β C * (matrixImageCard (majorMatrix C a) : ℝ)^(-(1:ℝ)/2))^d := by
  rw [majorKernel_tensor,minorBoxKernel_normalization,majorKernel_residue_norm,mul_pow,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show -(1:ℝ)/2 * d = -(d:ℝ)/2 by ring]
  ring

end
end LottTheorems.Simplex
