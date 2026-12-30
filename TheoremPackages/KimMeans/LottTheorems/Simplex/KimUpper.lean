import LottTheorems.Simplex.KimParabolic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Coordinates for block upper triangular matrices. Both integer and
real matrices use the same splitting of the index set, in column order. -/
open Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {R : Type} [CommRing R]

abbrev Sq (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
abbrev Rect (r s : ℕ) (R : Type) := Matrix (Fin r) (Fin s) R

def upper (A : Sq r R) (B : Rect r s R) (D : Sq s R) : Sq (r+s) R :=
  reindexAlgEquiv R R finSumFinEquiv (fromBlocks A B 0 D)

def splitMat (r s : ℕ) (M : Sq (r+s) R) :=
  reindexAlgEquiv R R (finSumFinEquiv (m:=r) (n:=s)).symm M

theorem upper_det (A : Sq r R) (B : Rect r s R) (D : Sq s R) :
    (upper A B D).det = A.det * D.det := by
  rw [upper,det_reindexAlgEquiv,det_fromBlocks_zero₂₁]

theorem upper_mul (A A' : Sq r R) (B B' : Rect r s R) (D D' : Sq s R) :
    upper A B D * upper A' B' D' = upper (A*A') (A*B'+B*D') (D*D') := by
  simp only [upper,← map_mul,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

theorem upper_one : upper (1 : Sq r R) (0 : Rect r s R) (1 : Sq s R) = 1 := by
  rw [upper,fromBlocks_one,map_one]

@[simp] theorem split_upper (A : Sq r R) (B : Rect r s R) (D : Sq s R) :
    splitMat r s (upper A B D) = fromBlocks A B 0 D :=
  (reindexAlgEquiv R R finSumFinEquiv).symm_apply_apply _

theorem upper_injective {A A' : Sq r R} {B B' : Rect r s R} {D D' : Sq s R}
    (h : upper A B D = upper A' B' D') : A = A' ∧ B = B' ∧ D = D' := by
  have he := congrArg (splitMat r s) h
  rw [split_upper,split_upper] at he
  exact ⟨by simpa using congrArg Matrix.toBlocks₁₁ he,
         by simpa using congrArg Matrix.toBlocks₁₂ he,
         by simpa using congrArg Matrix.toBlocks₂₂ he⟩

theorem upper_split (M : Sq (r+s) R) (h : (splitMat r s M).toBlocks₂₁ = 0) :
    upper (splitMat r s M).toBlocks₁₁ (splitMat r s M).toBlocks₁₂
      (splitMat r s M).toBlocks₂₂ = M := by
  unfold upper
  rw [← h,fromBlocks_toBlocks]
  exact (reindexAlgEquiv R R finSumFinEquiv).apply_symm_apply _

theorem upper_map {S : Type} [CommRing S] (f : R →+* S)
    (A : Sq r R) (B : Rect r s R) (D : Sq s R) :
    (upper A B D).map f = upper (A.map f) (B.map f) (D.map f) := by
  change reindex finSumFinEquiv finSumFinEquiv ((fromBlocks A B 0 D).map f) = _
  have he : (fromBlocks A B 0 D).map f = fromBlocks (A.map f) (B.map f) 0 (D.map f) := by
    ext (i|i) (j|j) <;> simp
  rw [he]
  rfl

end LottTheorems.Simplex.Kim
end
