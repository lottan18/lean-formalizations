import LottTheorems.Simplex.KimInteger

/-! The fibre over the coordinate plane. The integral parabolic acts
transitively on the second members of flags in this fibre. -/
open Module Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s b : ℕ}

abbrev Fibre (r s b : ℕ) := {F : KimFlags (r+s) r b // F.val.lower = baseLattice r s}

theorem base_invariant (u : integralP r s) :
    (baseLattice r s).map (SpecialLinearGroup.toLin' u.val).toLinearMap = baseLattice r s := by
  let e := SpecialLinearGroup.toLin' u.val
  rw [base_eq]
  ext x
  obtain ⟨v,rfl⟩ := e.surjective x
  constructor
  · rintro ⟨y,hy,h⟩
    have ey : y = v := e.injective h
    subst y
    rw [mem_integerPoints,← frame_integerCast_apply]
    exact (toP r s u).property _ hy
  · intro hv
    refine ⟨v,?_,rfl⟩
    rw [mem_integerPoints,← frame_integerCast_apply] at hv
    have h := ((toP r s u)⁻¹).property _ hv
    change frame (integerCast _ u.val)⁻¹ (frame (integerCast _ u.val) _) ∈ plane r s at h
    rwa [frame_inv,ContinuousLinearEquiv.symm_apply_apply] at h

def move (u : integralP r s) (F : Fibre r s b) : Fibre r s b :=
  ⟨kimMove u.val F.val, by
    change F.val.val.lower.map (SpecialLinearGroup.toLin' u.val).toLinearMap = _
    rw [F.property,base_invariant]⟩

theorem transit (hr : 0 < r) (F G : Fibre r s b) :
    ∃ u : integralP r s, kimMove u.val F.val = G.val := by
  obtain ⟨u,h⟩ := kimMove_transitive hr F.val G.val
  have h1 : F.val.val.lower.map (SpecialLinearGroup.toLin' u).toLinearMap = G.val.val.lower :=
    congrArg (fun W => W.val.lower) h
  rw [F.property,G.property] at h1
  have hp := preserves_span u _ h1
  rw [base_span] at hp
  exact ⟨⟨u,hp⟩,h⟩

def stabilizerHom (F : Fibre r s b) : kimStabilizer F.val →* P r s :=
  ((integerCast _).comp (kimStabilizer F.val).subtype).codRestrict _ fun u => by
    have h := (lowerHom F.val u).property
    change integerCast _ u.val ∈ parabolic (realSpan F.val.val.lower) at h
    rw [F.property,base_span] at h
    exact h

end LottTheorems.Simplex.Kim
end
