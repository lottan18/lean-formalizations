import FunctionFieldSarkozy.PrimeNumber
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped ComplexConjugate Classical
noncomputable section

section Local
variable {A : Type*} [CommRing A] [Fintype A]

/-- The function u_P in §5. A is the additive group of the residue field. -/
def u (x : A) : ℝ :=
  1 + (if x = 0 then 3 else 0) - (if x = 1 then 1 else 0) - (if x = -1 then 1 else 0)

def uHat (χ : AddChar A ℂ) : ℝ :=
  (if χ = 1 then 1 else 0) + (3-2*(χ 1).re)/Fintype.card A

theorem uHat_one : uHat (1 : AddChar A ℂ) = 1 + 1/(Fintype.card A:ℝ) := by
  simp [uHat]
  ring

theorem uHat_nonneg (χ : AddChar A ℂ) : 0 ≤ uHat χ := by
  have h : (χ 1).re ≤ 1 := (Complex.re_le_norm _).trans_eq (χ.norm_apply _)
  apply add_nonneg (by split <;> norm_num)
  exact div_nonneg (by linarith) (by positivity)

theorem u_transform (χ : AddChar A ℂ) :
    (∑ x : A, (u x:ℂ) * χ (-x)) / (Fintype.card A:ℂ) = uHat χ := by
  have h0 : (Fintype.card A:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : ∑ x, χ (-x) = if χ = 1 then (Fintype.card A:ℂ) else 0 := by
    refine (Equiv.sum_comp (Equiv.neg A) (fun x => χ x)).trans ?_
    split
    · exact AddChar.sum_eq_card_of_eq_one ‹_›
    · exact AddChar.sum_eq_zero_of_ne_one ‹_›
  simp only [u,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,apply_ite Complex.ofReal,
    Complex.ofReal_zero,Complex.ofReal_ofNat,sub_mul,add_mul,ite_mul,zero_mul,one_mul,
    sum_sub_distrib,sum_add_distrib,hh,Fintype.sum_ite_eq',neg_neg,neg_zero,AddChar.map_zero_eq_one,
    uHat,Complex.ofReal_div,Complex.ofReal_natCast,← Complex.add_conj]
  rw [AddChar.map_neg_eq_conj]
  split <;> field_simp <;> ring

theorem u_inversion (x : A) : ∑ χ : AddChar A ℂ, (uHat χ:ℂ) * χ x = u x := by
  have h0 : (Fintype.card A:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [← u_transform,div_mul_eq_mul_div,← sum_div,sum_mul,mul_assoc,
    ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_apply_eq_ite,neg_add_eq_zero,mul_ite,mul_zero]
  simp [eq_comm,h0]

def normFactor (q : ℝ) := (q/(q-1))^2 * (q/(q+3))

theorem normFactor_pos {q : ℝ} (hq : 1 < q) : 0 < normFactor q := by
  have hp : 0 < q := by linarith
  have hm : 0 < q-1 := by linarith
  unfold normFactor
  positivity

theorem normFactor_one {q : ℝ} (hq : 1 < q) : 1 ≤ normFactor q * (1+1/q) := by
  have hp : 0 < q := by linarith
  have hm : 0 < q-1 := by linarith
  unfold normFactor
  field_simp
  linarith

def lambdaLocal (x : A) : ℝ :=
  if x = 0 then 0 else (Fintype.card A:ℝ)/(Fintype.card A-1)

def hLocal (x : A) : ℝ :=
  (if x = 0 then 4 else 1) * ((Fintype.card A:ℝ)/(Fintype.card A+3))

theorem local_identity [Nontrivial A] (h : (2:A) ≠ 0) (x : A) :
    lambdaLocal (x+1)*lambdaLocal (x-1)*hLocal x =
      normFactor (Fintype.card A) * u x := by
  have ho : (1:A) ≠ -1 := by
    intro he
    apply h
    rw [← one_add_one_eq_two,add_eq_zero_iff_eq_neg]
    exact he
  simp only [lambdaLocal,hLocal,add_eq_zero_iff_eq_neg,sub_eq_zero,normFactor,u]
  by_cases h0 : x = 0
  · simp [h0]
    ring
  by_cases h1 : x = 1
  · simp [h1,ho]
  by_cases hn : x = -1
  · simp [hn,ho.symm]
  simp only [if_neg h0,if_neg h1,if_neg hn]
  ring

end Local
end
end FunctionFieldSarkozy.Paper
