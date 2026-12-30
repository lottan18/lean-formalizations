import FunctionFieldBourgain.ECSize
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Coefficient-space bound for independent polynomials -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I J E : Type*} [Fintype I] [Fintype J] [Field E] {n : ℕ}

def code (m : I → ℕ) := Finsupp.equivFunOnFinite.symm m

theorem code_monomial (m : I → ℕ) (x : E) :
    C x * (∏ i, X i ^ m i : MvPolynomial I E) = monomial (code m) x := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [code]

theorem support_low {P : MvPolynomial I E} (hP : P.totalDegree ≤ n)
    {m : I →₀ ℕ} (hm : coeff m P ≠ 0) : (fun i => m i) ∈ powers I n := by
  have he := (le_totalDegree (mem_support_iff.mpr hm)).trans hP
  rwa [Finsupp.sum_fintype _ _ (by simp),← mem_powers] at he

theorem low_coeff_ext {P Q : MvPolynomial I E} (hP : P.totalDegree ≤ n)
    (hQ : Q.totalDegree ≤ n) (h : ∀ m ∈ powers I n, coeff (code m) P = coeff (code m) Q) :
    P = Q := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : (fun i => m i) ∈ powers I n
  · have he := h _ hm
    change coeff (code (Finsupp.equivFunOnFinite m)) P =
      coeff (code (Finsupp.equivFunOnFinite m)) Q at he
    simpa only [code,Equiv.symm_apply_apply] using he
  · exact (not_ne_iff.mp (mt (support_low hP) hm)).trans
      (not_ne_iff.mp (mt (support_low hQ) hm)).symm

theorem independent_size [Fintype E] (P : J → MvPolynomial I E)
    (hP : ∀ j, (P j).totalDegree ≤ n)
    (hi : ∀ c : J → E, (∑ j, C (c j) * P j) = 0 → ∀ j, c j = 0) :
    Fintype.card J ≤ (powers I n).card := by
  let A (c : J → E) := ∑ j, C (c j) * P j
  have hd (c : J → E) : (A c).totalDegree ≤ n := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun j _ => ?_))
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hP j)
  let f (c : J → E) (m : ↥(powers I n)) := coeff (code m.val) (A c)
  have hf : Function.Injective f := by
    intro a b he
    have heq := low_coeff_ext (hd a) (hd b) (fun m hm => congrFun he ⟨m,hm⟩)
    have hsub : (∑ j, C (a j-b j) * P j) = 0 := by
      simp only [map_sub,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    exact funext fun j => sub_eq_zero.mp (hi _ hsub j)
  have hc := Fintype.card_le_of_injective _ hf
  rwa [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
    pow_le_pow_iff_right₀ (Fintype.one_lt_card (α:=E))] at hc

end FunctionFieldBourgain.EC
