import LottTheorems.Simplex.Arithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! # Unit pivots in rectangular matrices

The finite-ring Schur complement step in Lemma 8.4. The distinguished row
and column may be anywhere in the matrix, as needed for (8.10). -/

namespace LottTheorems.Simplex
open Matrix Finset
noncomputable section

variable {s t : ℕ} {R : Type*} [CommRing R]

/-- The residual block D − cu⁻¹b after pivoting on the chosen unit entry. -/
def pivotSchur (M : Matrix (Fin (s+1)) (Fin (t+1)) R)
    (i : Fin (s+1)) (j : Fin (t+1)) (u : Rˣ) : Matrix (Fin s) (Fin t) R :=
  fun r v => M (i.succAbove r) (j.succAbove v) -
    M (i.succAbove r) j * (↑u⁻¹ : R) * M i (j.succAbove v)

private theorem mulVec_split_at (M : Matrix (Fin (s+1)) (Fin (t+1)) R)
    (j : Fin (t+1)) (x : Fin (t+1) → R) (r : Fin (s+1)) :
    M.mulVec x r = M r j * x j + ∑ v : Fin t, M r (j.succAbove v) * x (j.succAbove v) :=
  (Fin.add_sum_removeNth j fun v => M r v * x v).symm

/-- The output shear subtracts the pivot row from each remaining output coordinate. -/
private def outputPivotEquiv (i : Fin (s+1)) (c : Fin s → R) :
    (Fin (s+1) → R) ≃ R × (Fin s → R) where
  toFun y := (y i, fun r => y (i.succAbove r) - c r * y i)
  invFun y := i.insertNth y.1 (fun r => y.2 r + c r*y.1)
  left_inv y := by
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨rfl, funext (fun r => by simp [Fin.removeNth])⟩
  right_inv y := by
    apply Prod.ext
    · simp
    · funext r
      simp

private theorem pivotSchur_mulVec (M : Matrix (Fin (s+1)) (Fin (t+1)) R)
    (i : Fin (s+1)) (j : Fin (t+1)) (u : Rˣ) (hu : M i j = u)
    (x : Fin (t+1) → R) (r : Fin s) :
    (pivotSchur M i j u).mulVec (j.removeNth x) r =
      M.mulVec x (i.succAbove r) - M (i.succAbove r) j * (↑u⁻¹ : R) * M.mulVec x i := by
  rw [mulVec_split_at M j x (i.succAbove r), mulVec_split_at M j x i, hu, mul_add]
  have h : M (i.succAbove r) j * (↑u⁻¹ : R) * ((u:R)*x j) =
      M (i.succAbove r) j * x j := by simp [mul_assoc]
  rw [h]
  unfold pivotSchur Matrix.mulVec dotProduct
  simp only [Fin.removeNth, sub_mul, sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- A unit pivot splits one copy of R off the image. -/
theorem matrixImageCard_unit_pivot [Finite R] (M : Matrix (Fin (s+1)) (Fin (t+1)) R)
    (i : Fin (s+1)) (j : Fin (t+1)) (u : Rˣ) (hu : M i j = u) :
    matrixImageCard M = Nat.card R * matrixImageCard (pivotSchur M i j u) := by
  let E := outputPivotEquiv i (fun r => M (i.succAbove r) j * (↑u⁻¹:R))
  let S := pivotSchur M i j u
  have hf (x : Fin (t+1) → R) :
      (E (M.mulVec x)).2 = S.mulVec (j.removeNth x) :=
    funext fun r => (pivotSchur_mulVec M i j u hu x r).symm
  have hmem (y : Fin (s+1) → R) : y ∈ Set.range M.mulVec ↔ (E y).2 ∈ Set.range S.mulVec := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_, (hf x).symm⟩
    · rintro ⟨v,hv⟩
      let x : Fin (t+1) → R := j.insertNth ((↑u⁻¹:R)*(y i - ∑ l : Fin t, M i (j.succAbove l)*v l)) v
      refine ⟨x, E.injective (Prod.ext ?_ ?_)⟩
      · change M.mulVec x i = y i
        rw [mulVec_split_at M j x i, hu]
        simp [x, ← mul_assoc]
      · simpa [hf, x] using hv
  let F : {y : R × (Fin s → R) // y.2 ∈ Set.range S.mulVec} ≃ R × Set.range S.mulVec :=
    { toFun := fun y => (y.1.1, ⟨y.1.2, y.2⟩)
      invFun := fun y => ⟨(y.1,y.2.1),y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card (R × Set.range S.mulVec) := Nat.card_congr ((E.subtypeEquiv hmem).trans F)
    _ = _ := Nat.card_prod _ _

end
end LottTheorems.Simplex
