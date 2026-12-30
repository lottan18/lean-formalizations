import LottTheorems.Simplex.Representation

/-! # Integer row-orthogonal matrix pairs, Lemma B.1
The rows of U and V have integer entries in the prescribed coordinate box.
-/
namespace LottTheorems.Simplex
open Finset
noncomputable section

/-- s-by-n integer matrices with entries in [−R,R]. -/
def integerMatrixBox (s n R : ℕ) : Finset (Fin s → Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Fintype.piFinset (fun _ => Icc (-(R:ℤ)) R))

@[simp] theorem card_integerMatrixBox (s n R : ℕ) :
    (integerMatrixBox s n R).card = (2*R+1)^(n*s) := by
  have h : ((R:ℤ) + 1 + (R:ℤ)).toNat = 2*R+1 := by omega
  simp [integerMatrixBox, Fintype.card_piFinset, Int.card_Icc, h, pow_mul]

/-- The pairs (U,V) counted in Lemma B.1, written using the row dot products. -/
def orthogonalMatrixPairs (s t n R : ℕ) :
    Finset ((Fin s → Fin n → ℤ) × (Fin t → Fin n → ℤ)) := by
  classical
  exact ((integerMatrixBox s n R).product (integerMatrixBox t n R)).filter
    (fun z => ∀ i j, latticeDot (z.1 i) (z.2 j) = 0)

end
end LottTheorems.Simplex
