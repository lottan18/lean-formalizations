import LottTheorems.Simplex.KimRectGram
import Mathlib.LinearAlgebra.Basis.Prod

/-! An adapted integral basis of the lifted sublattice. -/
open Matrix Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {ι : Type} {B : Submodule ℤ (Fin s → ℤ)}

def liftBasis (r : ℕ) (b : Basis ι ℤ B) : Basis (Fin r ⊕ ι) ℤ (liftLattice r B) :=
  ((Pi.basisFun ℤ (Fin r)).prod b).map (splitLift r B).symm

theorem liftBasis_left (b : Basis ι ℤ B) (i : Fin r) :
    splitVec r s ℤ (liftBasis r b (.inl i)).val = (Pi.single i 1,0) := by
  let e := (Pi.basisFun ℤ (Fin r)).prod b
  have h : splitLift r B (liftBasis r b (.inl i)) = e (.inl i) := by
    rw [liftBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · exact (congrArg Prod.fst h).trans (by simp [e,Pi.basisFun_apply])
  · exact (congrArg (fun z => z.2.val) h).trans (show (e (.inl i)).2.val = 0 by simp [e])

theorem liftBasis_right (b : Basis ι ℤ B) (j : ι) :
    splitVec r s ℤ (liftBasis r b (.inr j)).val = (0,(b j).val) := by
  let e := (Pi.basisFun ℤ (Fin r)).prod b
  have h : splitLift r B (liftBasis r b (.inr j)) = e (.inr j) := by
    rw [liftBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · exact (congrArg Prod.fst h).trans (by simp [e])
  · exact (congrArg (fun z => z.2.val) h).trans (show (e (.inr j)).2.val = (b j).val by simp [e])

theorem frame_leading (p : P r s) (x : Fin (r+s) → ℤ) (i : Fin r) :
    frame p.val (integerEmbedding _ x) (Fin.castAdd s i) =
      ∑ j : Fin r, tl p i j * ((splitVec r s ℤ x).1 j : ℝ) +
      ∑ j : Fin s, tr p i j * ((splitVec r s ℤ x).2 j : ℝ) := by
  rw [frame_apply,Fin.sum_univ_add]
  rfl

theorem frame_trailing (p : P r s) (x : Fin (r+s) → ℤ) (i : Fin s) :
    frame p.val (integerEmbedding _ x) (Fin.natAdd r i) =
      ∑ j : Fin s, br p i j * ((splitVec r s ℤ x).2 j : ℝ) := by
  have he := (plane_iff p.val).mp p.property
  have hz (j : Fin r) : p.val (Fin.natAdd r i) (Fin.castAdd s j) = 0 :=
    congrFun (congrFun he i) j
  rw [frame_apply,Fin.sum_univ_add]
  simp only [hz,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

end LottTheorems.Simplex.Kim
end
