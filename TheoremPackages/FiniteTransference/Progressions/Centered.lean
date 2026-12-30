import Progressions.Fourth
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Dual
open GCS Axis Forms Model
variable {I A : Type} [Fintype I] [DecidableEq I] {s M d N : ℕ} [NeZero N]

theorem joint_diagonal [Nonempty I] [NeZero s] (q : A → Fin s → Box d N)
    (a : I → A) (f : Box d N → ℝ) :
    0 ≤ cubeForm (joint M q a) (fun _ => f) := by
  let D := fun y : I × Fin s → Fin M => ∑ i, offset (q (a i)) (fun j => y (i,j))
  let i : I × Fin s := (Classical.arbitrary I,0)
  rw [GCS.transport D (Equiv.curry _ _ Bool) (Equiv.curry _ _ (Bool → Fin M))
    (joint M q a) (fun _ _ => rfl)]
  have he := reflected i D (fun _ => f) false
  exact (average_nonneg _ (fun _ => sq_nonneg _)).trans_eq he.symm

variable [Fintype A]
theorem slices (q : A → Fin s → Box d N) (F : (I → V s) → Box d N → ℝ) :
    cubeForm (groupShift (allShifts M q)) F =
      average (fun a : I → A => cubeForm (joint M q a) F) := by
  unfold cubeForm
  let e := (Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => T s M)).symm
  rw [← average_equiv e,average_prod_type]
  rfl

theorem centered_joint [Nonempty I] [NeZero s] (q : A → Fin s → Box d N)
    {nu : Box d N → ℝ} {η : ℝ}
    (hu : Uniform (groupShift (I:=I) (allShifts M q)) nu η) :
    average (fun a : I → A =>
      cubeNorm (joint M q a) (fun x => nu x - 1) ^ Fintype.card (I → V s)) ≤
      2 ^ Fintype.card (I → V s) * η := by
  have h := centered hu
  rw [slices] at h
  simp only [cubeNorm_pow_card,abs_of_nonneg (joint_diagonal q _ _)]
  exact le_trans (le_abs_self _) h

theorem double_of_uniform [NeZero s] (q : A → Fin s → Box d N)
    {nu : Box d N → ℝ} {η : ℝ}
    (hu : Uniform (groupShift (I:=Bool) (allShifts M q)) nu η) :
    Doubled M q nu (2 ^ Fintype.card (Bool → V s) * η) := by
  have h := centered_joint q hu
  rw [← average_equiv (Equiv.boolArrowEquivProd A).symm,average_prod_type] at h
  apply le_trans _ h
  apply average_mono
  intro a
  apply average_mono
  intro b
  rw [cubeNorm_pow_card,cubeNorm_pow_card]
  apply le_of_eq
  congr 1
  unfold cubeForm
  rw [← average_equiv (Equiv.boolArrowEquivProd (T s M)).symm
    (fun t : Bool → T s M => average (fun x => ∏ v, (nu (x +
      joint M q ((Equiv.boolArrowEquivProd A).symm (a,b)) t v) - 1)))]
  congr 1
  funext t
  congr 1
  funext x
  rw [← Equiv.prod_comp (Equiv.boolArrowEquivProd (V s)).symm (fun v => nu (x +
    joint M q ((Equiv.boolArrowEquivProd A).symm (a,b))
      ((Equiv.boolArrowEquivProd (T s M)).symm t) v) - 1)]
  refine prod_congr rfl fun u _ => ?_
  simp [joint,crossShift]
  rw [add_comm (shifts _ _ b _ _) (shifts _ _ a _ _)]

end Progressions.Dual
