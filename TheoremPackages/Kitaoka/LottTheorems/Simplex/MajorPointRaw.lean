import LottTheorems.Simplex.MajorKernelNorm

/-! Geometric averaging of the complete and physical operator factors. -/
namespace LottTheorems.Simplex
open Finset CircleMethod
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 700000

def majorPointWeight {K q : ℕ} [NeZero q] (P d : ℕ) (a : SimplexEdge K → ZMod q)
    (β : UnitAddTorus (SimplexEdge K)) : ℝ :=
  (modularNumeratorWeight (balancedCutTau K d) (fun e => a ((orderedEdgeEquiv K).symm e))).toReal *
    minorProduct P (2*balancedCutTau K d) β

theorem majorPointWeight_nonneg {K q : ℕ} [NeZero q] (P d : ℕ) (a : SimplexEdge K → ZMod q)
    (β : UnitAddTorus (SimplexEdge K)) : 0 ≤ majorPointWeight P d a β :=
  mul_nonneg ENNReal.toReal_nonneg (minorProduct_nonneg _ _ _)

theorem majorPointWeight_prod {K q : ℕ} [NeZero q] (P d : ℕ) (a : SimplexEdge K → ZMod q)
    (β : UnitAddTorus (SimplexEdge K)) :
    majorPointWeight P d a β =
      ∏ C : BalancedCut K,
        (minorNorm P β C * (matrixImageCard (majorMatrix C a) : ℝ)^(-(1:ℝ)/2)) ^
          (2 * balancedCutTau K d * balancedCutWeight K) := by
  unfold majorPointWeight minorProduct modularNumeratorWeight arithmeticCutFactor
  rw [ENNReal.toReal_prod,mul_comm,← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro C _
  have h : 0 ≤ minorNorm P β C := analyticCutNorm_nonneg _ _ _
  rw [Real.mul_rpow h (by positivity), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
  unfold majorMatrix
  congr 2
  ring

theorem majorRaw_bound {K d P q : ℕ} [NeZero q] [NeZero P] (hK : 2 ≤ K)
    (a : SimplexEdge K → ZMod q) (β : UnitAddTorus (SimplexEdge K))
    (F : Fin K → MajorRecord d P q → ℂ) :
    ‖majorRaw a β F‖ ≤ (P:ℝ)^((K:ℝ)*d/2) * Real.sqrt ((q:ℝ)^d)^K *
      (∏ i, cutL2 (F i)) * majorPointWeight P d a β := by
  rw [majorPointWeight_prod]
  have h (C : BalancedCut K) : 0 ≤ minorNorm P β C := analyticCutNorm_nonneg _ _ _
  apply minor_geometric_average hK _
    (fun C => mul_nonneg (h C) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (mul_nonneg (by positivity) (prod_nonneg fun _ _ => cutL2_nonneg _))
  intro C
  refine (majorRaw_cut C a β F).trans_eq ?_
  rw [major_kernel_scale]
  ring

end
end LottTheorems.Simplex
