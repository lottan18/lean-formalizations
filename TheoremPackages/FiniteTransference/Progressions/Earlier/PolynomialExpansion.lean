import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Fixed polynomials as bounded lists of products

The term list, its maximum product length and its total coefficient mass depend
only on the fixed polynomial, before the underlying finite probability space
or any list of test functions is chosen.
-/

namespace PrimeLattice.PolynomialExpansion
open scoped BigOperators

def termValue {C : Type*} (z : C → ℝ) (term : ℝ × List C) : ℝ :=
  term.1 * (term.2.map z).prod

def listValue {C : Type*} (z : C → ℝ) (terms : List (ℝ × List C)) : ℝ :=
  (terms.map (termValue z)).sum

theorem listValue_append {C : Type*} (z : C → ℝ) (s t : List (ℝ × List C)) :
    listValue z (s ++ t) = listValue z s + listValue z t := by
  simp [listValue]

theorem listValue_mul_variable {C : Type*} (z : C → ℝ)
    (s : List (ℝ × List C)) (c : C) :
    listValue z (s.map fun t => (t.1, t.2 ++ [c])) = listValue z s * z c := by
  induction s with
  | nil => simp [listValue]
  | cons t s ih =>
    simp only [List.map_cons, listValue, List.sum_cons]
    simp only [termValue, List.map_append, List.map_singleton, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    change t.1 * ((t.2.map z).prod * z c) +
      listValue z (s.map fun t => (t.1, t.2 ++ [c])) =
      (t.1 * (t.2.map z).prod + listValue z s) * z c
    rw [ih]
    ring

theorem exists_list_expansion {C : Type*} (P : MvPolynomial C ℝ) :
    ∃ s : List (ℝ × List C), ∀ z : C → ℝ, P.eval z = listValue z s := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨[(a, [])], fun z => by simp [listValue, termValue]⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s ++ t, fun z => by simp [listValue_append, hs z, ht z]⟩
  | mul_X p c hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨s.map (fun t => (t.1, t.2 ++ [c])), fun z => by
      simp [listValue_mul_variable, hs z]⟩

theorem exists_finite_expansion {C : Type*} (P : MvPolynomial C ℝ) :
    ∃ n : ℕ, ∃ a : Fin n → ℝ, ∃ factors : Fin n → List C,
      ∀ z : C → ℝ,
        P.eval z = ∑ e, a e * ((factors e).map z).prod := by
  obtain ⟨s, hs⟩ := exists_list_expansion P
  refine ⟨s.length, (fun e => (s.get e).1), (fun e => (s.get e).2), ?_⟩
  intro z
  rw [hs z]
  change (s.map (termValue z)).sum = ∑ e : Fin s.length, termValue z (s.get e)
  rw [← List.sum_ofFn]
  congr 1
  simpa using (List.ofFn_getElem_eq_map s (termValue z)).symm

structure Expansion {C : Type*} (P : MvPolynomial C ℝ) where
  termCount : ℕ
  coefficient : Fin termCount → ℝ
  factors : Fin termCount → List C
  degreeBound : ℕ
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  length_le : ∀ e, (factors e).length ≤ degreeBound
  coefficient_sum_le : ∑ e, |coefficient e| ≤ coefficientBound
  evaluation : ∀ z : C → ℝ,
    P.eval z = ∑ e, coefficient e * ((factors e).map z).prod

theorem exists_expansion {C : Type*} (P : MvPolynomial C ℝ) :
    Nonempty (Expansion P) := by
  classical
  obtain ⟨n, a, f, hf⟩ := exists_finite_expansion P
  refine ⟨⟨n, a, f, ∑ e, (f e).length, ∑ e, |a e|, ?_, ?_, le_rfl, hf⟩⟩
  · exact Finset.sum_nonneg fun e _ => abs_nonneg _
  · intro e
    exact Finset.single_le_sum (f := fun j => (f j).length)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ e)

end PrimeLattice.PolynomialExpansion
