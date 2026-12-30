import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Real.Basic
open Finset Matrix
namespace Early.Lattice

variable {d : ℕ}

noncomputable def chords (x : Fin (d+1) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => x i.succ ^ (j.val+1) - x i.castSucc ^ (j.val+1)

theorem independent {x : Fin (d+1) → ℝ} (hx : Function.Injective x) :
    LinearIndependent ℝ (chords x).row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  intro h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let f (i : Fin (d+1)) := ∑ j : Fin d, x i ^ (j.val+1) * v j
  have step (i : Fin d) : f i.succ = f i.castSucc := by
    apply sub_eq_zero.mp
    simp only [f,← sum_sub_distrib,← sub_mul]
    exact congrFun he i
  have hf (i : Fin (d+1)) : f i = f 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (step i).trans ih
  let u : Fin (d+1) → ℝ := Fin.cons (-f 0) v
  have hu : u = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hx
    intro i
    rw [Fin.sum_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
    exact neg_add_eq_zero.mpr (hf i).symm
  apply hv
  funext j
  simpa [u] using congrFun hu j.succ

end Early.Lattice
