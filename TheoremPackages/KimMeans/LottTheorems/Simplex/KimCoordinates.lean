import LottTheorems.Simplex.KimBlockHaar
import LottTheorems.Simplex.KimDiagonalHaar

/-! Kim's diagonal, radial and unipotent coordinates on the parabolic. -/
open MeasureTheory MeasureTheory.Measure Matrix Set SimplexDensity.UnimodularSpace
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

def param (hr : 0 < r) (hs : 0 < s) : DiagCoords r s × Block r s ≃ₜ P r s :=
  parabolicChart (diagonalChart hr hs)

def parabolicMeasure (hr : 0 < r) (hs : 0 < s) : Measure (P r s) :=
  ((diagonalMeasure r s).prod (blockVolume r s)).map (param hr hs)

instance parabolicMeasure_haar (hr : 0 < r) (hs : 0 < s) :
    IsHaarMeasure (parabolicMeasure hr hs) :=
  parabolic_haar (diagonalChart hr hs) (diagonalMeasure r s)
    (fun p => diagonal_preserving hr hs (pairOf p))

theorem pairOf_param (hr : 0 < r) (hs : 0 < s) (x : DiagCoords r s) (u : Block r s) :
    pairOf (param hr hs (x,u)) = diagonalPair hr hs x :=
  pairOf_assemble (diagonalPair hr hs x,u)

theorem shear_param (hr : 0 < r) (hs : 0 < s) (x : DiagCoords r s) (u : Block r s) :
    shear (param hr hs (x,u)) = u := shear_assemble (diagonalPair hr hs x,u)

def sectionOf (hr : 0 < r) (hs : 0 < s) (E : Set (DiagCoords r s)) : Set (P r s) :=
  {p | (diagonalChart hr hs).symm (pairOf p) ∈ E ∧ shear p ∈ unipotentCell (tl p) (br p)}

theorem preimage_sectionOf (hr : 0 < r) (hs : 0 < s) (E : Set (DiagCoords r s)) :
    param hr hs ⁻¹' sectionOf hr hs E =
      unipotentSection (fun z => (diagonalPair hr hs z).val.1)
        (fun z => (diagonalPair hr hs z).val.2) E := by
  ext ⟨x,u⟩
  have he := pairOf_param hr hs x u
  have h : tl (param hr hs (x,u)) = (diagonalPair hr hs x).val.1 :=
    congrArg (fun a => a.val.1) he
  have h' : br (param hr hs (x,u)) = (diagonalPair hr hs x).val.2 :=
    congrArg (fun a => a.val.2) he
  simp only [Set.mem_preimage,sectionOf,Set.mem_ofPred_eq,he,h,h',shear_param,
    unipotentSection,show diagonalPair hr hs x = diagonalChart hr hs x from rfl,
    Homeomorph.symm_apply_apply]

theorem measurable_sectionOf (hr : 0 < r) (hs : 0 < s) {E : Set (DiagCoords r s)}
    (hE : MeasurableSet E) : MeasurableSet (sectionOf hr hs E) := by
  have : BorelSpace (P r s) := inferInstanceAs (BorelSpace (Subtype (· ∈ P r s)))
  have h := (diagonalPair_continuous hr hs).subtype_val
  have he : MeasurableSet (param hr hs ⁻¹' sectionOf hr hs E) := by
    rw [preimage_sectionOf]
    exact measurable_unipotentSection h.fst.measurable h.snd.measurable hE
  have hb := he.preimage (param hr hs).symm.continuous.measurable
  have eq : (param hr hs).symm ⁻¹' (param hr hs ⁻¹' sectionOf hr hs E) = sectionOf hr hs E := by
    ext p
    simp only [Set.mem_preimage,Homeomorph.apply_symm_apply]
  rwa [eq] at hb

end LottTheorems.Simplex.Kim
end
