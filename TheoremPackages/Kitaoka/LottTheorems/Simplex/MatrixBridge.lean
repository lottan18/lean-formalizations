import LottTheorems.Simplex.MatrixBox
import SimplexDensity.Trace

/-! The trace calculation bounds each entry using a subtype. Appendix B
counts a filtered Finset. These counts agree even for empty matrices. -/
namespace LottTheorems.Simplex
open SimplexDensity.Trace
noncomputable section

theorem mem_matrix_box_iff {s n R : ℕ} (U : Fin s → Fin n → ℤ) :
    U ∈ integerMatrixBox s n R ↔ ∀ i j, U i j ∈ Finset.Icc (-(R:ℤ)) R := by
  simp only [integerMatrixBox, Fintype.mem_piFinset]

private def withBounds {s n R : ℕ} (U : Fin s → Fin n → ℤ)
    (h : U ∈ integerMatrixBox s n R) : BoundedMatrix R s n :=
  fun i j => ⟨U i j, (mem_matrix_box_iff U).mp h i j⟩

private theorem forgetBounds_mem {s n R : ℕ} (U : BoundedMatrix R s n) :
    (fun i j => (U i j).val) ∈ integerMatrixBox s n R :=
  (mem_matrix_box_iff _).mpr fun i j => (U i j).property

/-- Identifies every bounded row pair with its matrix counterpart. -/
def matrixPairEquiv (s t n R : ℕ) :
    ↥(orthogonalMatrixPairs s t n R) ≃ OrthogonalPairs R s t n where
  toFun z := by
    have h := Finset.mem_filter.mp z.property
    have h' := Finset.mem_product.mp h.1
    refine ⟨(withBounds z.val.1 h'.1, withBounds z.val.2 h'.2), ?_⟩
    apply Matrix.ext
    intro i j
    exact h.2 i j
  invFun z := by
    refine ⟨((fun i j => (z.val.1 i j).val), (fun i j => (z.val.2 i j).val)), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨forgetBounds_mem z.val.1, forgetBounds_mem z.val.2⟩, ?_⟩
    intro i j
    exact congrArg (fun A : Matrix (Fin s) (Fin t) ℤ => A i j) z.property
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrixPair_card (s t n R : ℕ) :
    (orthogonalMatrixPairs s t n R).card = orthogonalPairCount R s t n := by
  simpa only [Fintype.card_coe, orthogonalPairCount] using
    Fintype.card_congr (matrixPairEquiv s t n R)
end
end LottTheorems.Simplex
