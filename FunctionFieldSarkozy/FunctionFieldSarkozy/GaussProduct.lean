import FunctionFieldSarkozy.GaussBound
import Mathlib.Algebra.Group.Pi.Units

/-! Gauss sum of the principal character. Square factors give zero.
For a product of fields use the Chinese remainder theorem and the local
Ramanujan sum. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section

variable {A : Type*} [CommRing A] [Fintype A] {θ : AddChar A ℂ}

theorem gauss_one (θ : AddChar A ℂ) :
    gauss θ 1 = ∑ u : Aˣ, θ u.val := by
  simp only [gauss,AddChar.one_apply,mul_one]
  exact Equiv.sum_comp Additive.toMul (fun u : Aˣ => θ u.val)

theorem gauss_nilpotent (h : θ.IsPrimitive) {x : A} (hx : x ≠ 0) (h0 : x^2 = 0) :
    gauss θ 1 = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, θ (x*y) ≠ 1 := by
    by_contra! hh
    exact h hx (AddChar.ext _ _ hh)
  have hn : IsNilpotent (x*y) := ⟨2,by rw [mul_pow,h0,zero_mul]⟩
  let F := fun u : Aˣ =>
    (hn.isUnit_add_left_of_commute u.isUnit (Commute.all _ _)).unit
  have hi : Function.Injective F := by
    intro u v he
    have he' : u.val+x*y = v.val+x*y := congrArg Units.val he
    exact Units.ext (add_right_cancel he')
  let e := Equiv.ofBijective F ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have he : (∑ u : Aˣ, θ u.val) * θ (x*y) = ∑ u : Aˣ, θ u.val := by
    rw [sum_mul]
    simp only [← AddChar.map_add_eq_mul]
    exact Equiv.sum_comp e (fun u : Aˣ => θ u.val)
  rw [gauss_one]
  by_contra hne
  exact hy (mul_left_cancel₀ hne (he.trans (mul_one _).symm))

theorem sum_unit_field {B : Type*} [Field B] [Fintype B] (η : AddChar B ℂ) (h : η ≠ 1) :
    ∑ u : Bˣ, η u.val = -1 := by
  have he : ∑ u : Bˣ, η u.val = ∑ x ∈ univ.erase 0, η x := by
    refine sum_bij (fun u _ => u.val) (fun u _ => mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩)
      (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
    exact fun x hx => ⟨Units.mk0 x (mem_erase.mp hx).1,mem_univ _,rfl⟩
  have hh := AddChar.sum_eq_zero_of_ne_one h
  rw [← add_sum_erase _ _ (mem_univ 0),AddChar.map_zero_eq_one,← he] at hh
  exact eq_neg_of_add_eq_zero_right hh

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → Type*}
  [∀ i, Field (B i)] [∀ i, Fintype (B i)]

def component (θ : AddChar A ℂ) (e : A ≃+* ((i : ι) → B i)) (i : ι) : AddChar (B i) ℂ :=
  (θ.compAddMonoidHom e.symm.toAddMonoidHom).compAddMonoidHom
    { toFun := Pi.single i
      map_zero' := Pi.single_zero _
      map_add' := Pi.single_add _ }

omit [Fintype A] [Fintype ι] [∀ i, Fintype (B i)] in
theorem component_nontrivial (h : θ.IsPrimitive) (e : A ≃+* ((i : ι) → B i)) (i : ι) :
    component θ e i ≠ 1 := by
  intro he
  have hx : e.symm (Pi.single i 1) ≠ 0 := by
    intro hh
    have hh' := congrArg (fun a => e a i) hh
    simp at hh'
  apply h hx
  ext a
  rw [AddChar.mulShift_apply]
  have hh := congrArg (fun ν : AddChar (B i) ℂ => ν (e a i)) he
  change θ (e.symm (Pi.single i (e a i))) = 1 at hh
  rw [← one_mul (e a i),Pi.single_mul_left,map_mul,e.symm_apply_apply] at hh
  exact hh

omit [Fintype A] [∀ i, Fintype (B i)] in
theorem component_prod (θ : AddChar A ℂ) (e : A ≃+* ((i : ι) → B i)) (a : A) :
    θ a = ∏ i, component θ e i (e a i) := by
  let f (i : ι) := Pi.single i (e a i)
  have aux (s : Finset ι) : θ (e.symm (∑ i ∈ s, f i)) = ∏ i ∈ s, component θ e i (e a i) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi,map_add,AddChar.map_add_eq_mul,ih]
      rfl
  have hh := aux univ
  unfold f at hh
  rwa [univ_sum_single,e.symm_apply_apply] at hh

theorem gauss_fields (h : θ.IsPrimitive) (e : A ≃+* ((i : ι) → B i)) :
    gauss θ 1 = ∏ _ : ι, (-1:ℂ) := by
  let E : Aˣ ≃* ((i : ι) → (B i)ˣ) :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  have he : ∀ i, (-1:ℂ) = ∑ u : (B i)ˣ, component θ e i u.val :=
    fun i => (sum_unit_field _ (component_nontrivial h e i)).symm
  rw [gauss_one]
  refine Eq.trans ?_ (prod_congr rfl fun i _ => he i).symm
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv E.toEquiv _ _ (fun u => component_prod θ e u.val)

end Product
end
end FunctionFieldSarkozy.Paper.Hayes
