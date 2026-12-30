import LottTheorems.Simplex.KimSeries

/-! Integer changes of basis on the primitive flags of a fixed type.
Kim uses row vectors. Here the orbit is a left orbit with the inverse
translate in the formula for the Haar integral. -/
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex
variable {n r b : ℕ}

theorem kim_primitive_map (u : IntegerSL n) (L : Submodule ℤ (Fin n → ℤ))
    (h : IsPrimitive L) :
    IsPrimitive (L.map (Matrix.SpecialLinearGroup.toLin' u).toLinearMap) := by
  let e := Matrix.SpecialLinearGroup.toLin' u
  let T := frame (integerCast n u)
  have eq : L.map e.toLinearMap = integerPoints ((realSpan L).map T.toLinearMap) := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [mem_integerPoints, ← frame_integerCast_apply]
    constructor
    · rintro ⟨v,hv,hvy⟩
      have hy : y ∈ L := (e.injective hvy) ▸ hv
      exact ⟨integerEmbedding n y, Submodule.subset_span ⟨y,hy,rfl⟩, rfl⟩
    · rintro ⟨v,hv,hvy⟩
      refine ⟨y,?_,rfl⟩
      rw [show L = integerPoints (realSpan L) from h]
      change integerEmbedding n y ∈ realSpan L
      have hvy' : v = integerEmbedding n y := T.injective hvy
      exact hvy' ▸ hv
  rw [eq]
  exact integerPoints_primitive _

def kimMove (u : IntegerSL n) (F : KimFlags n r b) : KimFlags n r b :=
  let e := Matrix.SpecialLinearGroup.toLin' u
  ⟨⟨F.val.lower.map e.toLinearMap, F.val.upper.map e.toLinearMap,
    Submodule.map_mono F.val.inclusion,
    kim_primitive_map u _ F.val.lower_primitive,
    kim_primitive_map u _ F.val.upper_primitive⟩,
    (e.submoduleMap _).finrank_eq.symm.trans F.property.1,
    (e.submoduleMap _).finrank_eq.symm.trans F.property.2⟩

@[simp] theorem kimMove_one (F : KimFlags n r b) : kimMove 1 F = F := by
  apply kimFlags_ext <;> simp only [kimMove, map_one] <;> exact Submodule.map_id _

theorem kimMove_mul (u v : IntegerSL n) (F : KimFlags n r b) :
    kimMove (u*v) F = kimMove u (kimMove v F) := by
  apply kimFlags_ext <;> simp only [kimMove, map_mul] <;>
    exact Submodule.map_comp (Matrix.SpecialLinearGroup.toLin' v).toLinearMap
      (Matrix.SpecialLinearGroup.toLin' u).toLinearMap _

theorem kimMove_transitive (hr : 0 < r) (F G : KimFlags n r b) :
    ∃ u : IntegerSL n, kimMove u F = G := by
  obtain ⟨u,hl,hu⟩ := primitiveFlag_SL_transitive _ _ _ _
    F.val.lower_primitive F.val.upper_primitive G.val.lower_primitive G.val.upper_primitive
    F.val.inclusion G.val.inclusion (F.property.1.trans G.property.1.symm)
    (F.property.2.trans G.property.2.symm) (G.property.1.symm ▸ hr)
  exact ⟨u,kimFlags_ext hl hu⟩

theorem kimWindow_move (F : KimFlags n r b) (H₁ H₂ : ℝ) (u : IntegerSL n) :
    kimWindow (kimMove u F) H₁ H₂ =
    (fun x => (integerCast n u)⁻¹ * x) ⁻¹' kimWindow F H₁ H₂ := by
  ext x
  simp only [kimWindow, kimMove, Set.mem_ofPred_eq, Set.mem_preimage, kimHeight_map]

def kimStabilizer (F : KimFlags n r b) : Subgroup (IntegerSL n) where
  carrier := {u | kimMove u F = F}
  one_mem' := kimMove_one F
  mul_mem' := fun {u v} hu hv => by
    change kimMove (u*v) F = F
    rw [kimMove_mul, show kimMove v F = F from hv]
    exact hu
  inv_mem' := fun {u} hu => by
    change kimMove u⁻¹ F = F
    calc
      _ = kimMove u⁻¹ (kimMove u F) := congrArg _ (Eq.symm hu)
      _ = F := by rw [← kimMove_mul, inv_mul_cancel, kimMove_one]

end LottTheorems.Simplex
end
