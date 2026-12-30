import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # Image sizes of the rectangular matrices in Section 8

Lott–Magyar–Ponagandla, arXiv:2609.13126v4. Finite image cardinalities
are used for the complete cut operator in Lemma 8.2 and its local moments
in Lemma 8.4. -/

namespace LottTheorems.Simplex
open Matrix
open scoped Classical
noncomputable section

/-- The cardinality of the image of the map x ↦ Mx. -/
def matrixImageCard {ι κ R : Type*} [Fintype κ] [Semiring R] (M : Matrix ι κ R) : ℕ :=
  Nat.card (Set.range M.mulVec)

theorem matrixImageCard_pos {ι κ R : Type*} [Finite ι] [Fintype κ] [Fintype R]
    [Semiring R] (M : Matrix ι κ R) : 0 < matrixImageCard M := by
  unfold matrixImageCard
  let : Nonempty (Set.range M.mulVec) := ⟨⟨M.mulVec 0, 0, rfl⟩⟩
  exact Nat.card_pos


/-- Relabeling the row and column indices preserves the cardinality of the image. -/
theorem matrixImageCard_submatrix_equiv {ι κ ι' κ' R : Type*} [Fintype κ] [Fintype κ']
    [Semiring R] (M : Matrix ι κ R) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    matrixImageCard (M.submatrix e f) = matrixImageCard M := by
  let F : Set.range (M.submatrix e f).mulVec ≃ Set.range M.mulVec :=
    { toFun := fun y => ⟨y.val ∘ e.symm, by
        obtain ⟨x,hx⟩ := y.property
        refine ⟨x ∘ f.symm, ?_⟩
        rw [← hx, Matrix.submatrix_mulVec_equiv]
        funext i
        simp⟩
      invFun := fun y => ⟨y.val ∘ e, by
        obtain ⟨x,hx⟩ := y.property
        refine ⟨x ∘ f, ?_⟩
        rw [Matrix.submatrix_mulVec_equiv, ← hx]
        simp [Function.comp_assoc]⟩
      left_inv := fun y => Subtype.ext (by funext i; simp)
      right_inv := fun y => Subtype.ext (by funext i; simp) }
  exact Nat.card_congr F

theorem matrixImageCard_reindex {ι κ ι' κ' R : Type*} [Fintype κ] [Fintype κ']
    [Semiring R] (M : Matrix ι κ R) (e : ι ≃ ι') (f : κ ≃ κ') :
    matrixImageCard (Matrix.reindex e f M) = matrixImageCard M :=
  matrixImageCard_submatrix_equiv M e.symm f.symm


/-- Transport both finite matrix sums in (8.9)–(8.10) to other row and
column labels, keeping the distinguished entry together with the image size. -/
theorem sum_matrixEntry_imageCard_reindex {ι κ ι' κ' R B : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype R] [Semiring R]
    [AddCommMonoid B] (e : ι ≃ ι') (f : κ ≃ κ') (i : ι) (j : κ) (w : R → ℕ → B) :
    (∑ M : Matrix ι κ R, w (M i j) (matrixImageCard (2 • M))) =
      ∑ M : Matrix ι' κ' R, w (M (e i) (f j)) (matrixImageCard (2 • M)) := by
  classical
  apply Fintype.sum_equiv (Matrix.reindex e f) _ _
  intro M
  have h : (2 • Matrix.reindex e f M) = Matrix.reindex e f (2 • M) := rfl
  rw [h, matrixImageCard_reindex]
  simp

end
end LottTheorems.Simplex
