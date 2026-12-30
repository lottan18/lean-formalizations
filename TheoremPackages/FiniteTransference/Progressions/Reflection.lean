import Progressions.Faces

open Finset PrimeLattice.IndependentBases
noncomputable section
namespace Progressions.GCS
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype G] [AddCommGroup G]

def splitEquiv (i : I) : ((Rest i (Bool → J) × G) × (J × J)) ≃ Samples I J × G where
  toFun p := (splice i ((Equiv.boolArrowEquivProd J).symm p.2) p.1.1,p.1.2)
  invFun q := ((((Equiv.funSplitAt i (Bool → J)) q.1).2,q.2),
    Equiv.boolArrowEquivProd J (((Equiv.funSplitAt i (Bool → J)) q.1).1))
  left_inv := by
    rintro ⟨⟨t,x⟩,a⟩
    simp only [splice,Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨t,x⟩
    simp only [splice,Equiv.symm_apply_apply,Prod.mk.eta]

theorem split_cube (i : I) (D : (I → J) → G) (F : Bits I → G → ℝ) :
    cube D F = average (fun p =>
      average (side i D F p false) * average (side i D F p true)) := by
  let f := fun q : Samples I J × G => ∏ v, F v (q.2 + D (val q.1 v))
  have he : cube D F = average f := (av_prod f).symm
  rw [he,← average_equiv (splitEquiv i) f,av_prod]
  congr 1
  funext p
  rw [← av_mul]
  congr 1
  funext y
  exact split_vertices i D F p ((Equiv.boolArrowEquivProd J).symm y)

theorem reflected (i : I) (D : (I → J) → G) (F : Bits I → G → ℝ) (b : Bool) :
    cube D (overwrite i b F) = average (fun p => average (side i D F p b)^2) := by
  rw [split_cube i]
  simp only [side_overwrite,sq]

theorem reflection (i : I) (D : (I → J) → G) (F : Bits I → G → ℝ) :
    |cube D F|^2 ≤ |cube D (overwrite i false F)| * |cube D (overwrite i true F)| := by
  rw [sq_abs,← abs_mul]
  apply le_trans _ (le_abs_self _)
  rw [split_cube i D F,reflected,reflected]
  exact av_cs _ _

def mix (S : Finset I) (v u : Bits I) : Bits I :=
  fun j => if j ∈ S then v j else u j

def flip (i : I) : Equiv.Perm (Bits I) :=
  let f := fun v : Bits I => Function.update v i (!v i)
  let h : Function.Involutive f := by
    intro v
    funext j
    by_cases hj : j = i
    · simp [f,hj]
    · simp [f,hj]
  ⟨f,f,h,h⟩

omit [Fintype I] in
theorem mix_eq (S : Finset I) (i : I) (hi : i ∉ S) (v u : Bits I) :
    mix S v (Function.update u i (v i)) = mix (insert i S) v u ∧
    mix S v (Function.update u i (!v i)) = mix (insert i S) (flip i v) u := by
  constructor <;> funext j <;> by_cases hj : j = i
  all_goals simp [mix,flip,hj,hi]

end Progressions.GCS
