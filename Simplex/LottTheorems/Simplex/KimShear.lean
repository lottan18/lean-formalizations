import LottTheorems.Simplex.KimPlane

/-! Use p = diag(A,D) [1,U; 0,1]. In this order left multiplication
acts by translation in the U variable on each fixed diagonal fibre. -/
open Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

@[simp] theorem tl_block (A : Sq r ℝ) (B : Rect r s ℝ) (D : Sq s ℝ) (h) :
    tl (block A B D h) = A := by
  change (splitMat r s (upper A B D)).toBlocks₁₁ = _
  rw [split_upper,toBlocks_fromBlocks₁₁]

@[simp] theorem tr_block (A : Sq r ℝ) (B : Rect r s ℝ) (D : Sq s ℝ) (h) :
    tr (block A B D h) = B := by
  change (splitMat r s (upper A B D)).toBlocks₁₂ = _
  rw [split_upper,toBlocks_fromBlocks₁₂]

@[simp] theorem br_block (A : Sq r ℝ) (B : Rect r s ℝ) (D : Sq s ℝ) (h) :
    br (block A B D h) = D := by
  change (splitMat r s (upper A B D)).toBlocks₂₂ = _
  rw [split_upper,toBlocks_fromBlocks₂₂]

theorem blocks_mul (p q : P r s) :
    tl (p*q) = tl p * tl q ∧ tr (p*q) = tl p * tr q + tr p * br q ∧ br (p*q) = br p * br q := by
  apply upper_injective
  rw [← upper_mul,upper_recover,upper_recover,upper_recover]
  rfl

theorem tl_unit (p : P r s) : IsUnit (tl p).det :=
  IsUnit.of_mul_eq_one _ (block_det p)

theorem br_unit (p : P r s) : IsUnit (br p).det :=
  IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (block_det p))

def shear (p : P r s) := (tl p)⁻¹ * tr p

theorem tl_shear (p : P r s) : tl p * shear p = tr p := by
  rw [shear,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (tl_unit p),Matrix.one_mul]

theorem shear_mul (p q : P r s) :
    shear (p*q) = shear q + (tl q)⁻¹ * shear p * br q := by
  calc
    _ = (tl (p*q))⁻¹ * tr (p*q) := rfl
    _ = (tl (p*q))⁻¹ * (tl (p*q) * (shear q + (tl q)⁻¹ * shear p * br q)) := by
      congr 1
      rw [(blocks_mul p q).1,(blocks_mul p q).2.1,Matrix.mul_add,
        Matrix.mul_assoc,tl_shear,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc (tl p) (tl q),Matrix.mul_nonsing_inv _ (tl_unit q),
        Matrix.mul_one,tl_shear]
    _ = _ := by
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (tl_unit _),Matrix.one_mul]

end LottTheorems.Simplex.Kim
end
