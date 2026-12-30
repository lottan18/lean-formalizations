import FunctionFieldBourgain.ECBezout
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # First-order coordinates at a nonsingular point -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I E : Type*} [Fintype I] [Field E]

def along (x : I → E) (D : I → MvPolynomial I E) :
    MvPolynomial I E →+* Polynomial (MvPolynomial I E) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (C (x i)) + Polynomial.X * Polynomial.C (D i))

omit [Fintype I] in
theorem along_scalar (x : I → E) (D : I → MvPolynomial I E) (a : E) :
    along x D (C a) = Polynomial.C (C a) := by
  rw [along,eval₂Hom_C]
  rfl

omit [Fintype I] in
theorem along_X (x : I → E) (D : I → MvPolynomial I E) (i : I) :
    along x D (X i) = Polynomial.C (C (x i)) + Polynomial.X * Polynomial.C (D i) := by
  exact eval₂_X _ _ _

omit [Fintype I] in
theorem constant_C (y : MvPolynomial I E) :
    Polynomial.constantCoeff (Polynomial.C y) = y := by simp [Polynomial.constantCoeff_apply]

omit [Fintype I] in
theorem along_constant (x : I → E) (D : I → MvPolynomial I E) (P : MvPolynomial I E) :
    Polynomial.constantCoeff (along x D P) = C (eval x P) := by
  have he : Polynomial.constantCoeff.comp (along x D) = C.comp (eval x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,along_scalar,constant_C,RingHom.comp_apply,eval_C]
    · intro i
      rw [RingHom.comp_apply,along_X,map_add,map_mul,constant_C,constant_C,
        RingHom.comp_apply,eval_X]
      simp [Polynomial.constantCoeff_apply]
  exact RingHom.congr_fun he P

theorem along_tangent (x : I → E) (D : I → MvPolynomial I E) (P : MvPolynomial I E) :
    ∃ Q : Polynomial (MvPolynomial I E),
      along x D P = Polynomial.C (C (eval x P)) + Polynomial.X * Q ∧
      Polynomial.constantCoeff Q = ∑ i, C (eval x (pderiv i P)) * D i := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp [along_scalar],by simp⟩
  | add P R hP hR =>
    obtain ⟨Q,hQ,hQ'⟩ := hP
    obtain ⟨S,hS,hS'⟩ := hR
    exact ⟨Q+S,by simp only [map_add,hQ,hS]; ring,
      by simp only [map_add,hQ',hS',add_mul,sum_add_distrib]⟩
  | mul_X P j hP =>
    obtain ⟨Q,hQ,hQ'⟩ := hP
    refine ⟨Q * Polynomial.C (C (x j)) + along x D P * Polynomial.C (D j),?_,?_⟩
    · rw [map_mul,along_X,map_mul,eval_X,map_mul,map_mul,hQ]
      ring
    · rw [map_add,map_mul,map_mul,hQ',constant_C,along_constant,constant_C]
      simp only [pderiv_mul,map_add,map_mul,eval_X,add_mul,sum_add_distrib]
      apply congrArg₂ (· + ·)
      · rw [sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
      · rw [sum_eq_single j]
        · simp only [pderiv_X_self,map_one,mul_one]
        · intro b _ hb
          simp only [pderiv_X_of_ne (Ne.symm hb),map_zero,mul_zero,zero_mul]
        · simp

end FunctionFieldBourgain.EC
