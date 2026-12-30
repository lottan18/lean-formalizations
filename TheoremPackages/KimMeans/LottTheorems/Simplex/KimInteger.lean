import LottTheorems.Simplex.KimCoordinates
import LottTheorems.Simplex.KimDiagonalInteger
import LottTheorems.Simplex.KimStandard

/-! Integral points of the parabolic. The upper right integral block
is written ZD so that the integer translation acts last. -/
open Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

def integralP (r s : ℕ) : Subgroup (IntegerSL (r+s)) :=
  (P r s).comap (integerCast (r+s))

def toP (r s : ℕ) : integralP r s →* P r s :=
  ((integerCast _).comp (integralP r s).subtype).codRestrict _ (fun u => u.property)

def atBlocks (d : IntDiag r s) (B : IntBlock r s) : P r s :=
  block (castDiag d).val.1 (castBlock B) (castDiag d).val.2 (castDiag d).property

def integralBlock (d : IntDiag r s) (B : IntBlock r s) : integralP r s := by
  let u : IntegerSL (r+s) := ⟨upper d.val.1 B d.val.2,(upper_det _ _ _).trans d.property⟩
  refine ⟨u,?_⟩
  change integerCast _ u ∈ P r s
  have he : integerCast _ u = (atBlocks d B).val :=
    Subtype.ext (upper_map (Int.castRingHom ℝ) _ _ _)
  rw [he]
  exact (atBlocks d B).property

theorem toP_integralBlock (d : IntDiag r s) (B : IntBlock r s) :
    toP r s (integralBlock d B) = atBlocks d B := by
  apply Subtype.ext
  exact Subtype.ext (upper_map (Int.castRingHom ℝ) _ _ _)

theorem integral_block_surj (u : integralP r s) :
    ∃ d : IntDiag r s, ∃ B : IntBlock r s, u = integralBlock d B := by
  let m := splitMat r s u.val.val
  have he : m.toBlocks₂₁ = 0 := by
    have h := (plane_iff (integerCast _ u.val)).mp u.property
    ext i j
    change u.val.val (Fin.natAdd r i) (Fin.castAdd s j) = 0
    have ha : (u.val.val (Fin.natAdd r i) (Fin.castAdd s j) : ℝ) = 0 := congrFun (congrFun h i) j
    exact_mod_cast ha
  have hq : upper m.toBlocks₁₁ m.toBlocks₁₂ m.toBlocks₂₂ = u.val.val := upper_split _ he
  have hd : m.toBlocks₁₁.det * m.toBlocks₂₂.det = 1 := by
    rw [← upper_det _ m.toBlocks₁₂,hq]
    exact u.val.property
  exact ⟨⟨(m.toBlocks₁₁,m.toBlocks₂₂),hd⟩,m.toBlocks₁₂,Subtype.ext (Subtype.ext hq.symm)⟩

def fullBlock (d : IntDiag r s) (Z : IntBlock r s) : integralP r s :=
  integralBlock d (Z * d.val.2)

theorem fullBlock_surj (u : integralP r s) :
    ∃ d : IntDiag r s, ∃ Z : IntBlock r s, u = fullBlock d Z := by
  obtain ⟨d,B,rfl⟩ := integral_block_surj u
  have h : IsUnit d.val.2.det := IsUnit.of_mul_eq_one_right _ d.property
  refine ⟨d,B * d.val.2⁻¹,?_⟩
  rw [fullBlock,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.mul_one]

def pureShift (Z : IntBlock r s) : P r s :=
  block 1 (castBlock Z) 1 (by simp)

theorem fullBlock_factor (d : IntDiag r s) (Z : IntBlock r s) :
    toP r s (fullBlock d Z) = pureShift Z * atBlocks d 0 := by
  rw [fullBlock,toP_integralBlock]
  have hz : castBlock (0 : IntBlock r s) = 0 := by ext; simp
  apply block_ext
  · rw [(blocks_mul _ _).1]
    simp [pureShift,atBlocks]
  · rw [(blocks_mul _ _).2.1]
    simp [pureShift,atBlocks,hz,castBlock_mul,castDiag]
  · rw [(blocks_mul _ _).2.2]
    simp [pureShift,atBlocks]

theorem pairOf_mul (p q : P r s) :
    pairOf (p*q) = diagonalProd (pairOf p) (pairOf q) := by
  apply Subtype.ext
  exact Prod.ext (blocks_mul p q).1 (blocks_mul p q).2.2

theorem pairOf_fullBlock_mul (p : P r s) (d : IntDiag r s) (Z : IntBlock r s) :
    pairOf (toP r s (fullBlock d Z) * p) = diagonalProd (castDiag d) (pairOf p) := by
  rw [pairOf_mul,fullBlock,toP_integralBlock]
  exact congrArg (fun x => diagonalProd x (pairOf p)) (by
    apply Subtype.ext
    simp [pairOf,atBlocks])

end LottTheorems.Simplex.Kim
end
