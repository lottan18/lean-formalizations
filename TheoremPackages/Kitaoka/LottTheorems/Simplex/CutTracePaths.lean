import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Expanding a matrix trace as a sum over cyclic paths. -/

namespace LottTheorems.Simplex
noncomputable section
open Finset Fintype Matrix
open scoped Classical

variable {X : Type*} [Fintype X]

private def openCutPath (A : Matrix X X ℂ) {n : ℕ} (a b : X) (z : Fin n → X) : ℂ :=
  (∏ k : Fin n, A ((Fin.cons a z : Fin (n+1) → X) k.castSucc) (z k)) * A ((Fin.cons a z : Fin (n+1) → X) (Fin.last n)) b

private theorem openCutPath_cons (A : Matrix X X ℂ) {n : ℕ} (a b j : X) (z : Fin n → X) :
    openCutPath A a b (Fin.cons j z) = A a j * openCutPath A j b z := by
  simp [openCutPath, Fin.prod_univ_succ, Fin.castSucc_succ, mul_assoc]

private theorem pow_eq_sum_openCutPath (A : Matrix X X ℂ) (n : ℕ) (a b : X) :
    (A^(n+1)) a b = ∑ z : Fin n → X, openCutPath A a b z := by
  induction n generalizing a b with
  | zero => simp [openCutPath]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp (openCutPath A a b)]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun z _ =>
      (openCutPath_cons A a b j z).symm))

/-- Ordinary matrix multiplication, with the closing edge displayed explicitly.
This includes n=0, in which case the trace is the sum of the diagonal. -/
theorem trace_pow_eq_sum_cyclic (A : Matrix X X ℂ) (n : ℕ) :
    (A^(n+1)).trace = ∑ z : Fin (n+1) → X,
      (∏ k : Fin n, A (z k.castSucc) (z k.succ)) * A (z (Fin.last n)) (z 0) := by
  change (∑ a : X, (A^(n+1)) a a) = _
  simp_rw [pow_eq_sum_openCutPath]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp (fun z =>
      (∏ k : Fin n, A (z k.castSucc) (z k.succ)) * A (z (Fin.last n)) (z 0))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  change openCutPath A a a z = (∏ k : Fin n, A ((Fin.cons a z : Fin (n+1) → X) k.castSucc)
    ((Fin.cons a z : Fin (n+1) → X) k.succ)) * A ((Fin.cons a z : Fin (n+1) → X) (Fin.last n))
      ((Fin.cons a z : Fin (n+1) → X) 0)
  simp only [Fin.cons_succ, Fin.cons_zero, openCutPath]

/-- Distribute the intermediate edge sums and the closing edge sum, using the
column entry at the final time as the last coordinate of the column path. -/
theorem prod_sum_with_last {Y : Type*} [Fintype Y] (n : ℕ) (F : Fin n → Y → ℂ)
    (G : Y → ℂ) : (∏ k, ∑ y, F k y) * (∑ y, G y) =
      ∑ z : Fin (n+1) → Y, (∏ k, F k (z k.castSucc)) * G (z (Fin.last n)) := by
  rw [Fintype.prod_sum, Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Y)).sum_comp (fun z =>
      (∏ k, F k (z k.castSucc)) * G (z (Fin.last n)))]
  simp [Fintype.sum_prod_type, Fin.snocEquiv_apply]

end
end LottTheorems.Simplex
