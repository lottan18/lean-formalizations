import LottTheorems.Simplex.KimInteger
import LottTheorems.Simplex.KimDiagonalDomain

/-! A single Borel fundamental domain for the integral parabolic. -/
open Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

theorem cell_shift (p : P r s) (Z : IntBlock r s) :
    shear (pureShift Z * p) ∈ unipotentCell (tl (pureShift Z * p)) (br (pureShift Z * p)) ↔
    shear p + (tl p)⁻¹ * castBlock Z * br p ∈ unipotentCell (tl p) (br p) := by
  have hh : shear (pureShift Z) = castBlock Z := by
    simp [shear,pureShift]
  rw [shear_mul,hh,(blocks_mul _ _).1,(blocks_mul _ _).2.2]
  simp [pureShift]

theorem fullBlock_in_section (p : P r s) (d : IntDiag r s) (Z : IntBlock r s)
    (hr : 0 < r) (hs : 0 < s) (E : Set (DiagCoords r s)) :
    toP r s (fullBlock d Z) * p ∈ sectionOf hr hs E ↔
      (diagonalChart hr hs).symm (diagonalProd (castDiag d) (pairOf p)) ∈ E ∧
      let q := atBlocks d 0 * p
      shear q + (tl q)⁻¹ * castBlock Z * br q ∈ unipotentCell (tl q) (br q) := by
  simp only [sectionOf,Set.mem_ofPred_eq,pairOf_fullBlock_mul]
  rw [fullBlock_factor,mul_assoc,cell_shift]

theorem parabolic_transversal (hr : 0 < r) (hs : 0 < s)
    {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}
    (h₁ : KimDomain D₁) (h₂ : KimDomain D₂) :
    transversal (toP r s) (sectionOf hr hs (diagonalDomain D₁ D₂)) := by
  intro p
  obtain ⟨d,hd,ud⟩ := diagonal_transversal hr hs h₁ h₂ (pairOf p)
  let q := atBlocks d 0 * p
  obtain ⟨Z,hZ,uZ⟩ := unipotentCell_transversal (tl_unit q).ne_zero (br_unit q).ne_zero (shear q)
  refine ⟨fullBlock d Z, (fullBlock_in_section _ _ _ _ _ _).mpr ⟨hd,hZ⟩,?_⟩
  intro u hu
  obtain ⟨e,Y,rfl⟩ := fullBlock_surj u
  obtain ⟨he,hY⟩ := (fullBlock_in_section _ _ _ _ _ _).mp hu
  have eq := ud _ he
  subst e
  rw [uZ _ hY]

end LottTheorems.Simplex.Kim
end
