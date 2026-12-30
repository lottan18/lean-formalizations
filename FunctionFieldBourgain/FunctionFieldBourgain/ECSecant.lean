import FunctionFieldBourgain.ECField

/-! # Hensel uniqueness for a square multivariate system
The secant matrix agrees with the Jacobian modulo the prime.
Multiplying by its adjugate handles all powers at once. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I R E : Type*} [Fintype I] [CommRing R] [CommRing E]

theorem secant (φ : R →+* E) (x y : I → R) (he : ∀ i, φ (x i) = φ (y i))
    (P : MvPolynomial I R) :
    ∃ B : I → R, eval x P - eval y P = ∑ i, B i * (x i - y i) ∧
      ∀ i, φ (B i) = φ (eval x (pderiv i P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp,by simp⟩
  | add P Q hp hq =>
    obtain ⟨B,hB,hB'⟩ := hp
    obtain ⟨D,hD,hD'⟩ := hq
    refine ⟨fun i => B i + D i,?_,by simp [hB',hD']⟩
    simp only [add_mul,sum_add_distrib,map_add,← hB,← hD]
    ring
  | mul_X P j hp =>
    obtain ⟨B,hB,hB'⟩ := hp
    refine ⟨fun i => B i * y j + if i = j then eval x P else 0,?_,?_⟩
    · simp only [map_mul,eval_X,add_mul,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq',mem_univ,↓reduceIte]
      simp_rw [mul_right_comm (B _) (y j)]
      rw [← sum_mul,← hB]
      ring
    · intro i
      by_cases h : i = j
      · subst i
        simp [hB',he j]; ring
      · simp [h,hB',he j,mul_comm]

variable {F : Type*} [Field F] {w : Polynomial F} {l : ℕ}

def residueJac (w : Polynomial F) (G : I → MvPolynomial I (Polynomial F))
    (x : I → Polynomial F) :=
  Matrix.of fun i j => AdjoinRoot.mk w (eval x (pderiv j (G i)))

theorem hensel (hw : Irreducible w) {G : I → MvPolynomial I (Polynomial F)}
    {x y : I → Polynomial F} (he : ∀ i, AdjoinRoot.mk w (x i) = AdjoinRoot.mk w (y i))
    (hG : ∀ i, w^l ∣ eval x (G i) - eval y (G i)) (hr : (residueJac w G x).det ≠ 0) :
    ∀ i, w^l ∣ x i - y i := by
  choose B hB hB' using fun i => secant (AdjoinRoot.mk w) x y he (G i)
  let A := Matrix.of B
  have heq : (AdjoinRoot.mk w).mapMatrix A = residueJac w G x := by
    ext i j
    exact hB' i j
  have hc : IsCoprime (w^l) A.det := by
    apply IsCoprime.pow_left
    rw [hw.coprime_iff_not_dvd,← AdjoinRoot.mk_eq_zero,RingHom.map_det,heq]
    exact hr
  have hv (i) : w^l ∣ A.mulVec (x-y) i := (hG i).trans (dvd_of_eq (hB i))
  have ht (i) : w^l ∣ A.adjugate.mulVec (A.mulVec (x-y)) i :=
    Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hv j) _)
  intro i
  specialize ht i
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at ht
  exact hc.dvd_of_dvd_mul_left ht

end FunctionFieldBourgain.EC
