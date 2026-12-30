import FunctionFieldBourgain.ECRank

/-! # Nonsingular Bézout bound over finite fields
For each given point choose an interpolation polynomial and local coordinates
in which the equations have independent linear terms. Multiply the interpolation
polynomials by all monomials in the equations of bounded weighted degree.
Looking at the lowest nonzero degree in local coordinates proves independence. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I J E : Type*} [Fintype I] [Fintype J] [Field E]

def family (G : I → MvPolynomial I E) (H : J → MvPolynomial I E)
    (a : J) (m : I → ℕ) := H a * ∏ i, G i ^ m i

variable {G : I → MvPolynomial I E} {H : J → MvPolynomial I E}

structure Coordinates (G : I → MvPolynomial I E) (H : J → MvPolynomial I E) where
  lift : J → MvPolynomial I E →+* Polynomial (MvPolynomial I E)
  tangent : J → I → Polynomial (MvPolynomial I E)
  scalar : ∀ a x, lift a (C x) = Polynomial.C (C x)
  point : ∀ a b, Polynomial.constantCoeff (lift a (H b)) = if a = b then 1 else 0
  zero : ∀ a i, lift a (G i) = Polynomial.X * tangent a i
  linear : ∀ a i, Polynomial.constantCoeff (tangent a i) = X i

omit [Fintype J] in
theorem local_coeff (h : Coordinates G H) (a b : J) (m n : I → ℕ) (x : E)
    (hmn : ∑ i, m i ≤ ∑ i, n i) :
    coeff (code m) ((h.lift a (C x * family G H b n)).coeff (∑ i, m i)) =
      if (a=b ∧ m=n) then x else 0 := by
  have he : h.lift a (C x * family G H b n) =
      Polynomial.X^(∑ i, n i) * (Polynomial.C (C x) * h.lift a (H b) *
        ∏ i, h.tangent a i ^ n i) := by
    simp only [family,map_mul,h.scalar,map_prod,map_pow,h.zero,mul_pow,prod_mul_distrib,
      prod_pow_eq_pow_sum]
    ring
  rw [he,Polynomial.coeff_X_pow_mul']
  split_ifs with hnm h₁ h₂
  · obtain ⟨rfl,rfl⟩ := h₁
    rw [Nat.sub_self,← Polynomial.constantCoeff_apply,map_mul,map_mul,
      show Polynomial.constantCoeff (Polynomial.C (C x : MvPolynomial I E)) = C x by simp [Polynomial.constantCoeff_apply],h.point,if_pos rfl,mul_one,map_prod]
    simp only [map_pow,h.linear,code_monomial,coeff_monomial,if_true]
  · rw [le_antisymm hmn hnm,Nat.sub_self,← Polynomial.constantCoeff_apply,map_mul,map_mul,
      show Polynomial.constantCoeff (Polynomial.C (C x : MvPolynomial I E)) = C x by simp [Polynomial.constantCoeff_apply],h.point,map_prod]
    simp only [map_pow,h.linear]
    by_cases hab : a=b
    · have hne : code n ≠ code m :=
        fun e => h₁ ⟨hab,(Finsupp.equivFunOnFinite.symm.injective e).symm⟩
      rw [if_pos hab,mul_one,code_monomial,coeff_monomial,if_neg hne]
    · rw [if_neg hab,mul_zero,zero_mul,coeff_zero]
  · exact (hnm (h₂.2 ▸ le_rfl)).elim
  · exact coeff_zero _

theorem family_independent (h : Coordinates G H) (S : Finset (I → ℕ))
    (c : J × ↥S → E) (hc : (∑ j, C (c j) * family G H j.1 j.2.val) = 0) :
    ∀ j, c j = 0 := by
  by_contra! hh
  let A := univ.filter (fun j => c j ≠ 0)
  have ha : A.Nonempty := by
    obtain ⟨j,hj⟩ := hh
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image A (fun x => ∑ i, x.2.val i) ha
  let T (P : MvPolynomial I E) :=
    coeff (code j.2.val) ((h.lift j.1 P).coeff (∑ i, j.2.val i))
  have he := congrArg T hc
  dsimp only [T] at he
  rw [map_sum,Polynomial.finsetSum_coeff,coeff_sum,map_zero,Polynomial.coeff_zero,
    coeff_zero,sum_eq_single j] at he
  · rw [local_coeff h _ _ _ _ _ le_rfl,if_pos ⟨rfl,rfl⟩] at he
    exact (mem_filter.mp hj).2 he
  · intro k hk hne
    by_cases hz : c k = 0
    · simp [hz]
    rw [local_coeff h _ _ _ _ _ (hmin k (mem_filter.mpr ⟨hk,hz⟩)),if_neg]
    exact fun hh => hne (Prod.ext hh.1 (Subtype.ext hh.2)).symm
  · simp

theorem bezout [Fintype E] {d : I → ℕ} (hd : ∀ i, 0 < d i)
    (hdeg : ∀ i, (G i).totalDegree ≤ d i) (h : Coordinates G H) :
    Fintype.card J ≤ ∏ i, d i := by
  let B := univ.sup fun j => (H j).totalDegree
  apply degree_product_bound hd B
  intro n
  let S := weighted d n
  let P (j : J × ↥S) := family G H j.1 j.2.val
  have hP (j) : (P j).totalDegree ≤ n+B := by
    rw [Nat.add_comm]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add (le_sup (f:=fun j =>
      (H j).totalDegree) (mem_univ j.1)) ?_)
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (mem_filter.mp j.2.2).2)
    apply sum_le_sum
    intro i _
    refine (totalDegree_pow _ _).trans ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (hdeg i)
  have hc := independent_size P hP (family_independent h S)
  rwa [Fintype.card_prod,Fintype.card_coe] at hc

end FunctionFieldBourgain.EC
