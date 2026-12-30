import LottTheorems.Simplex.KimFibre

/-! Identification of the fibre with primitive lattices of the quotient. -/
open Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s d : ℕ}

def intSection (r s : ℕ) (x : Fin s → ℤ) :=
  (splitVec r s ℤ).symm (0,x)

def realSection (r s : ℕ) : Ambient s →ₗ[ℝ] Ambient (r+s) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
    (splitVec r s ℝ).symm.toLinearMap.comp <|
      (LinearMap.inr ℝ (Fin r → ℝ) (Fin s → ℝ)).comp
        (WithLp.linearEquiv 2 ℝ _).toLinearMap

theorem tail_section (x : Fin s → ℤ) : intTail r s (intSection r s x) = x :=
  congrArg Prod.snd ((splitVec r s ℤ).apply_symm_apply (0,x))

theorem section_embedding (x : Fin s → ℤ) :
    realSection r s (integerEmbedding s x) = integerEmbedding (r+s) (intSection r s x) := by
  let y := intSection r s x
  let w := WithLp.ofLp (integerEmbedding s x)
  change WithLp.toLp 2 ((splitVec r s ℝ).symm (0,w)) = integerEmbedding (r+s) y
  apply (WithLp.linearEquiv 2 ℝ (Fin (r+s) → ℝ)).injective
  apply (splitVec r s ℝ).injective
  change (splitVec r s ℝ) ((splitVec r s ℝ).symm (0,w)) = _
  rw [LinearEquiv.apply_symm_apply]
  have he : splitVec r s ℤ y = (0,x) := (splitVec r s ℤ).apply_symm_apply _
  apply Prod.ext
  · ext i
    change 0 = (y (Fin.castAdd s i) : ℝ)
    have hi : y (Fin.castAdd s i) = 0 := congrArg (fun z => z.1 i) he
    rw [hi,Int.cast_zero]
  · ext j
    change (x j : ℝ) = (y (Fin.natAdd r j) : ℝ)
    have hj : y (Fin.natAdd r j) = x j := congrArg (fun z => z.2 j) he
    rw [hj]

theorem primitive_of_lift {B : Submodule ℤ (Fin s → ℤ)}
    (h : IsPrimitive (liftLattice r B)) : IsPrimitive B := by
  have he : B = integerPoints ((realSpan (liftLattice r B)).comap (realSection r s)) := by
    ext x
    rw [mem_integerPoints,Submodule.mem_comap,section_embedding,← mem_integerPoints,
      ← show liftLattice r B = _ from h]
    change x ∈ B ↔ intTail r s (intSection r s x) ∈ B
    rw [tail_section]
  rw [he]
  exact integerPoints_primitive _

abbrev QuotientLattices (s d : ℕ) :=
  {B : Submodule ℤ (Fin s → ℤ) // IsPrimitive B ∧ finrank ℤ B = d}

theorem lift_map (F : Fibre r s (r+d)) :
    liftLattice r (F.val.val.upper.map (intTail r s)) = F.val.val.upper := by
  apply Submodule.comap_map_eq_self
  change baseLattice r s ≤ F.val.val.upper
  exact F.property.symm.le.trans F.val.val.inclusion

def quotientOf (F : Fibre r s (r+d)) : QuotientLattices s d :=
  ⟨F.val.val.upper.map (intTail r s),primitive_of_lift (r:=r)
     (by rw [lift_map]; exact F.val.val.upper_primitive),
   Nat.add_left_cancel (n:=r) (by rw [← rank_lift,lift_map]; exact F.val.property.2)⟩

def fibreEquiv (r s d : ℕ) : QuotientLattices s d ≃ Fibre r s (r+d) where
  toFun B := ⟨standardPair r B.val B.property.1 B.property.2,rfl⟩
  invFun := quotientOf
  left_inv B := by
    apply Subtype.ext
    exact Submodule.map_comap_eq_of_surjective (f:=intTail r s)
      (fun x => ⟨intSection r s x,tail_section x⟩) B.val
  right_inv F := by
    apply Subtype.ext
    exact kimFlags_ext F.property.symm (lift_map F)

end LottTheorems.Simplex.Kim
end
