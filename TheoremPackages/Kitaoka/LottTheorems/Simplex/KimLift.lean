import LottTheorems.Simplex.KimPlane
import LottTheorems.Simplex.KimStabilizer

/-! The standard first member and the inverse image of a primitive
sublattice of the quotient. The chosen bases respect the block order. -/
open Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

def splitVec (r s : ℕ) (R : Type) [CommRing R] :
    (Fin (r+s) → R) ≃ₗ[R] (Fin r → R) × (Fin s → R) :=
  (LinearEquiv.piCongrLeft' R (fun _ : Fin (r+s) => R)
    (finSumFinEquiv (m:=r) (n:=s)).symm).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ R R)

def realTail (r s : ℕ) : Ambient (r+s) →ₗ[ℝ] Ambient s :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
    (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp <|
      (splitVec r s ℝ).toLinearMap.comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

def intTail (r s : ℕ) : (Fin (r+s) → ℤ) →ₗ[ℤ] (Fin s → ℤ) :=
  (LinearMap.snd ℤ (Fin r → ℤ) (Fin s → ℤ)).comp (splitVec r s ℤ).toLinearMap

theorem tail_embedding (x : Fin (r+s) → ℤ) :
    realTail r s (integerEmbedding _ x) = integerEmbedding _ (intTail r s x) := rfl

def liftLattice (r : ℕ) (B : Submodule ℤ (Fin s → ℤ)) :
    Submodule ℤ (Fin (r+s) → ℤ) := B.comap (intTail r s)

theorem lift_primitive (B : Submodule ℤ (Fin s → ℤ)) (hB : IsPrimitive B) :
    IsPrimitive (liftLattice r B) := by
  have he : liftLattice r B = integerPoints ((realSpan B).comap (realTail r s)) := by
    ext x
    change intTail r s x ∈ B ↔ integerEmbedding _ x ∈ (realSpan B).comap (realTail r s)
    rw [Submodule.mem_comap,tail_embedding,← mem_integerPoints,← show B = _ from hB]
  rw [he]
  exact integerPoints_primitive _

def splitLift (r : ℕ) (B : Submodule ℤ (Fin s → ℤ)) :
    liftLattice r B ≃ₗ[ℤ] (Fin r → ℤ) × B where
  toFun x := ((splitVec r s ℤ x.val).1,⟨intTail r s x.val,x.property⟩)
  invFun z := ⟨(splitVec r s ℤ).symm (z.1,z.2.val),by
    change ((splitVec r s ℤ) ((splitVec r s ℤ).symm (z.1,z.2.val))).2 ∈ B
    rw [LinearEquiv.apply_symm_apply]
    exact z.2.property⟩
  left_inv x := Subtype.ext ((splitVec r s ℤ).symm_apply_apply x.val)
  right_inv z := by
    have h := (splitVec r s ℤ).apply_symm_apply (z.1,z.2.val)
    exact Prod.ext (congrArg (fun z : (Fin r → ℤ) × (Fin s → ℤ) => z.1) h) (Subtype.ext (congrArg (fun z : (Fin r → ℤ) × (Fin s → ℤ) => z.2) h))
  map_add' x y := by
    apply Prod.ext
    · exact congrArg (fun z : (Fin r → ℤ) × (Fin s → ℤ) => z.1) (map_add (splitVec r s ℤ) x.val y.val)
    · exact Subtype.ext (map_add (intTail r s) _ _)
  map_smul' c x := by
    apply Prod.ext
    · exact congrArg (fun z : (Fin r → ℤ) × (Fin s → ℤ) => z.1) (map_smul (splitVec r s ℤ) c x.val)
    · exact Subtype.ext (map_smul (intTail r s) _ _)

theorem rank_lift (B : Submodule ℤ (Fin s → ℤ)) :
    finrank ℤ (liftLattice r B) = r + finrank ℤ B := by
  rw [(splitLift r B).finrank_eq,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]

end LottTheorems.Simplex.Kim
end
