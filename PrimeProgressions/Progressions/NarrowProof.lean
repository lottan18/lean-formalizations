import Progressions.PSZBox
import Progressions.BoundedNarrow
import Progressions.Cited

/-! The reduction for the prime lattice paper with recurrence and
bounded concatenation proved internally. The two estimates involving
the Selberg weight remain separate mathematical obligations. -/

namespace Progressions.Lattice
open Reference Forms

theorem of_forms_and_pet {χ : ℝ → ℝ} (hc : Cutoff χ)
    (hA : A1 χ) (hp : latticePET χ) : latticeTheorem := by
  apply Repair.theorem_1 PSZ.polynomial_grid
  intro d hd k P hP hgen hinj
  exact BoundedSplit.combine hd hgen (by norm_num) (by norm_num) (by norm_num) hc
    (hp d hd k P hP hgen hinj)
    (rectangles_of_scalar (latticeScalar d)
      (fun _ _ _ _ _ => majorant_uniform_of_scalar) (hA d hd))

end Progressions.Lattice

