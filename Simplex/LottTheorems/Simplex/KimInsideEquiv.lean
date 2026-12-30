import LottTheorems.Simplex.KimFront

/-! The primitive lattices of the inner block parametrize the fibre. -/
open Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim.Inside
variable {r s a : ℕ}

theorem front_rank (s : ℕ) (B : Submodule ℤ (Fin r → ℤ)) :
    finrank ℤ (B.map (front r s)) = finrank ℤ B :=
  (Submodule.equivMapOfInjective _ (front_inj r s) B).finrank_eq.symm

def inside (s : ℕ) (B : QuotientLattices r a) : Inner r s a :=
  ⟨⟨⟨B.val.map (front r s), baseLattice r s,
      by rw [← front_range]; rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩,
      front_primitive s B.property.1,by rw [base_eq]; exact integerPoints_primitive _⟩,
     (front_rank s B.val).trans B.property.2,base_rank r s⟩,rfl⟩

theorem inside_map (F : Inner r s a) :
    (F.val.val.lower.comap (front r s)).map (front r s) = F.val.val.lower := by
  have h : F.val.val.lower ≤ LinearMap.range (front r s) := by
    rw [front_range]
    exact F.val.val.inclusion.trans F.property.le
  rw [Submodule.map_comap_eq,inf_eq_right.mpr h]

def insideEquiv (r s a : ℕ) : QuotientLattices r a ≃ Inner r s a where
  toFun := inside s
  invFun F := ⟨F.val.val.lower.comap (front r s),proj_primitive F.val.val.lower_primitive,
    by rw [← front_rank s,inside_map]; exact F.val.property.1⟩
  left_inv B := Subtype.ext (Submodule.comap_map_eq_of_injective (front_inj r s) B.val)
  right_inv F := Subtype.ext (kimFlags_ext (inside_map F) F.property.symm)

end LottTheorems.Simplex.Kim.Inside
end
