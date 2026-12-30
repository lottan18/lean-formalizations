import LottTheorems.Simplex.ArithmeticPivot
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! # Counting matrices by a prescribed unit pivot

The unnormalized matrix moment and the fixed-pivot count used twice in
the proof of Lemma 8.4. -/

namespace LottTheorems.Simplex
open Matrix Finset
open scoped Classical
noncomputable section

variable {R : Type*} [Fintype R] [CommRing R] {s t : ℕ}

def matrixWeight (τ : ℝ) (M : Matrix (Fin s) (Fin t) R) : ℝ :=
  (matrixImageCard M : ℝ)^(-τ)

/-- The unnormalized sum Wₛ,ₜ over all matrices with coefficients in R. -/
def matrixMoment (R : Type*) [Fintype R] [CommRing R] (s t : ℕ) (τ : ℝ) : ℝ :=
  ∑ M : Matrix (Fin s) (Fin t) R, matrixWeight τ M

omit [Fintype R] in
theorem matrixWeight_nonneg (τ : ℝ) (M : Matrix (Fin s) (Fin t) R) :
    0 ≤ matrixWeight τ M := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem matrixMoment_nonneg (s t : ℕ) (τ : ℝ) : 0 ≤ matrixMoment R s t τ :=
  sum_nonneg fun _ _ => matrixWeight_nonneg _ _

private def blockEquiv (i : Fin (s+1)) (j : Fin (t+1)) :
    (R × (Fin t → R) × (Fin s → R) × Matrix (Fin s) (Fin t) R) ≃
      Matrix (Fin (s+1)) (Fin (t+1)) R where
  toFun x := i.insertNth (j.insertNth x.1 x.2.1)
    (fun r => j.insertNth (x.2.2.1 r) (x.2.2.2 r))
  invFun M := (M i j, fun v => M i (j.succAbove v), fun r => M (i.succAbove r) j,
    fun r v => M (i.succAbove r) (j.succAbove v))
  left_inv x := by ext <;> simp
  right_inv M := by
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · exact Fin.insertNth_self_removeNth j (M i)
    · funext r
      exact Fin.insertNth_self_removeNth j (M (i.succAbove r))

omit [Fintype R] [CommRing R] in
private theorem blockEquiv_apply (i : Fin (s+1)) (j : Fin (t+1)) (u : R)
    (b : Fin t → R) (c : Fin s → R) (D : Matrix (Fin s) (Fin t) R) :
    blockEquiv i j (u,b,c,D) = i.insertNth (j.insertNth u b)
      (fun r => j.insertNth (c r) (D r)) := rfl

/-- For a fixed pivot row and column this counts their free entries and sums
the residual block exactly. It holds over every finite commutative ring. -/
theorem sum_matrixWeight_unit_pivot_le (τ : ℝ) (i : Fin (s+1)) (j : Fin (t+1)) :
    (∑ M : Matrix (Fin (s+1)) (Fin (t+1)) R,
      if IsUnit (M i j) then matrixWeight τ M else 0) ≤
      (Fintype.card R : ℝ)^(s+t+1) * (Fintype.card R : ℝ)^(-τ) * matrixMoment R s t τ := by
  let E := blockEquiv (R := R) i j
  let B := (Fintype.card R : ℝ)^(-τ) * matrixMoment R s t τ
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (matrixMoment_nonneg ..)
  rw [← Equiv.sum_comp E]
  simp only [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u : R, ∑ b : Fin t → R, ∑ c : Fin s → R, B := by
      refine sum_le_sum fun u _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
      have hp (D : Matrix (Fin s) (Fin t) R) : (E (u,b,c,D)) i j = u := by simp only [E, blockEquiv_apply, Fin.insertNth_apply_same]
      simp only [hp]
      by_cases hu : IsUnit u
      · simp only [if_pos hu]
        let v := hu.unit
        let C : Matrix (Fin s) (Fin t) R := fun r l => c r * (↑v⁻¹:R) * b l
        have hS (D : Matrix (Fin s) (Fin t) R) :
            pivotSchur (E (u,b,c,D)) i j v = D-C := by
          ext r l
          simp only [pivotSchur, E, blockEquiv_apply, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove, C]
          rfl
        have hcard (D : Matrix (Fin s) (Fin t) R) :
            matrixWeight τ (E (u,b,c,D)) = (Fintype.card R : ℝ)^(-τ) * matrixWeight τ (D-C) := by
          rw [matrixWeight, matrixImageCard_unit_pivot _ i j v ((hp D).trans hu.unit_spec.symm),
            hS, Nat.card_eq_fintype_card, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
          rfl
        simp_rw [hcard]
        rw [← mul_sum]
        unfold B matrixMoment
        apply le_of_eq
        congr 1
        exact Equiv.sum_comp (Equiv.subRight C) (matrixWeight τ)
      · simpa [hu] using hB
    _ = _ := by
      simp [B, pow_add]
      ring

end
end LottTheorems.Simplex
