import LottTheorems.Simplex.KimBlocks
import LottTheorems.Simplex.KimColumns

/-! Height in the quotient by the first lattice. The top block of each
lift is immaterial to its Gram determinant. -/
open Matrix Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {ι : Type} {B : Submodule ℤ (Fin s → ℤ)}

def tailColumns (p : P r s) (b : Basis ι ℤ B) : Matrix (Fin s) ι ℝ :=
  Matrix.of fun i j => matrixOperator s (br p) (integerEmbedding _ (b j).val) i

def liftColumns (p : P r s) (b : Basis ι ℤ B) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ ι) ℝ :=
  Matrix.of fun i j => frame p.val (integerEmbedding _ (liftBasis r b j).val) (finSumFinEquiv i)

theorem liftColumns_eq (p : P r s) (b : Basis ι ℤ B) :
    liftColumns p b = fromBlocks (tl p) (liftColumns p b).toBlocks₁₂ 0 (tailColumns p b) := by
  ext (i|i) (j|j)
  · change frame p.val (integerEmbedding _ (liftBasis r b (.inl j)).val) (Fin.castAdd s i) = tl p i j
    rw [frame_leading,liftBasis_left]
    simp [Pi.single_apply]
  · rfl
  · change frame p.val (integerEmbedding _ (liftBasis r b (.inl j)).val) (Fin.natAdd r i) = 0
    rw [frame_trailing,liftBasis_left]
    simp
  · change frame p.val (integerEmbedding _ (liftBasis r b (.inr j)).val) (Fin.natAdd r i) =
      matrixOperator s (br p) (integerEmbedding _ (b j).val) i
    rw [frame_trailing,liftBasis_right]
    rfl

theorem lift_height_sq (p : P r s) (B : Submodule ℤ (Fin s → ℤ)) :
    kimHeight (liftLattice r B) p.val ^ 2 =
      (tl p⁻¹).det ^ 2 * transportedDet (matrixOperator s (br p⁻¹)) B ^ 2 := by
  let b := Module.finBasis ℤ B
  unfold kimHeight
  rw [transportedDet_sq_gram _ _ (liftBasis r b),transportedDet_sq_gram _ _ b,
    gram_split,gram_columns]
  change ((liftColumns p⁻¹ b)ᵀ * liftColumns p⁻¹ b).det =
    (tl p⁻¹).det ^ 2 * ((tailColumns p⁻¹ b)ᵀ * tailColumns p⁻¹ b).det
  rw [liftColumns_eq,rect_gram_det _ _ _ (tl_unit _)]

theorem lift_height (p : P r s) (B : Submodule ℤ (Fin s → ℤ)) :
    kimHeight (liftLattice r B) p.val =
      |(tl p⁻¹).det| * transportedDet (matrixOperator s (br p⁻¹)) B := by
  apply (sq_eq_sq₀ (kimHeight_pos _ _).le
    (mul_nonneg (abs_nonneg _) (transportedDet_nonneg _ _))).mp
  rw [mul_pow,sq_abs,lift_height_sq]

theorem det_bot (g : Ambient s →L[ℝ] Ambient s) :
    transportedDet g (⊥ : Submodule ℤ (Fin s → ℤ)) = 1 := by
  let B : Submodule ℤ (Fin s → ℤ) := ⊥
  have : IsEmpty (Fin (finrank ℤ B)) := by rw [show finrank ℤ B = 0 by simp [B]]; infer_instance
  apply (sq_eq_sq₀ (transportedDet_nonneg _ B) zero_le_one).mp
  rw [transportedDet_sq_gram _ B (Module.finBasis ℤ B),Matrix.det_isEmpty,one_pow]

theorem base_height (p : P r s) :
    kimHeight (baseLattice r s) p.val = |(tl p⁻¹).det| := by
  rw [baseLattice,lift_height,det_bot,mul_one]

end LottTheorems.Simplex.Kim
end
