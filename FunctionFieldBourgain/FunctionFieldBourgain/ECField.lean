import FunctionFieldBourgain.ECCoordinates

/-! # Nonsingular zeros over a finite field
Kuo–Liu–Zhao Proposition 4.1 with l=1 and n=m. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I J E : Type*} [Fintype I] [Fintype J] [Field E] [Fintype E]

def pointIndicator (x : I → E) : MvPolynomial I E :=
  ∏ i, (1-(X i-C (x i))^(Fintype.card E - 1))

theorem point_eval (x y : I → E) :
    eval y (pointIndicator x) = if y=x then 1 else 0 := by
  simp only [pointIndicator,map_prod,map_sub,map_pow,map_one,eval_X,eval_C]
  split_ifs with he
  · subst y
    have hp : Fintype.card E - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt Fintype.one_lt_card)
    simp [zero_pow hp]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    apply prod_eq_zero (mem_univ i)
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hi),sub_self]

def jac (G : I → MvPolynomial I E) (x : I → E) :=
  Matrix.of fun i j => eval x (pderiv j (G i))

omit [Fintype E] in
theorem local_direction (G : I → MvPolynomial I E) (x : I → E) (h : (jac G x).det ≠ 0) :
    ∃ D : I → MvPolynomial I E, ∀ i,
      (∑ j, C (eval x (pderiv j (G i))) * D j) = X i := by
  let A := (C : E →+* MvPolynomial I E).mapMatrix (jac G x)
  have hu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    unfold A
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr h).map _
  obtain ⟨D,hD⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu X
  exact ⟨D,fun i => congrFun hD i⟩

theorem field_bound (G : I → MvPolynomial I E) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) (hdeg : ∀ i, (G i).totalDegree ≤ d i)
    (x : J → I → E) (hx : Function.Injective x) (hz : ∀ a i, eval (x a) (G i) = 0)
    (hr : ∀ a, (jac G (x a)).det ≠ 0) :
    Fintype.card J ≤ ∏ i, d i := by
  choose D hD using fun a => local_direction G (x a) (hr a)
  choose Q hQ hQ' using fun a i => along_tangent (x a) (D a) (G i)
  let H (a) := pointIndicator (x a)
  refine bezout (H:=H) hd hdeg ⟨fun a => along (x a) (D a),Q,
    fun a => along_scalar _ _,?_,?_,?_⟩
  · intro a b
    dsimp only [H]
    simp only [along_constant,point_eval,hx.eq_iff]
    split <;> simp
  · intro a i
    simpa only [hz,map_zero,zero_add] using hQ a i
  · exact fun a i => (hQ' a i).trans (hD a i)

end FunctionFieldBourgain.EC
