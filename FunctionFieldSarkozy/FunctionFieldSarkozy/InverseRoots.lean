import FunctionFieldSarkozy.LogDerivative

/-!
Weil's inverse-root bound for the L-functions of Hayes characters.
The Euler product is specified coefficient by coefficient. At degree n
only the primes of degree at most n need to be included.
-/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {ℓ n d : ℕ} {r : K[X]}

def inverseEuler (ν : AddChar (Classes r ℓ) ℂ) (n : ℕ) :=
  ∏ k ∈ Icc 1 n, ∏ p : unitsAt r k, factor k (ν (label ℓ p))

def rootsProduct (α : Fin d → ℂ) := ∏ i, factor 1 (α i)

/-- The single external input. The L-function of each nonprincipal
Hayes character is a polynomial of degree at most ℓ + deg r - 1
with every inverse root of magnitude at most √q. -/
def InverseRootBound (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ r : K[X], r.Monic → ∀ (ℓ : ℕ) (ν : AddChar (Classes r ℓ) ℂ), ν ≠ 1 →
    ∃ (d : ℕ) (α : Fin d → ℂ), d+1 ≤ ℓ+r.natDegree ∧
      (∀ i, ‖α i‖ ≤ Real.sqrt (Fintype.card K:ℝ)) ∧
      ∀ n : ℕ, (X:ℂ[X])^(n+1) ∣ inverseEuler ν n * rootsProduct α - 1

def primeTerms (ν : AddChar (Classes r ℓ) ℂ) (n : ℕ) :=
  ∑ k ∈ Icc 1 n, ∑ p : unitsAt r k, contributions n k (ν (label ℓ p))

theorem matches_euler (ν : AddChar (Classes r ℓ) ℂ) (n : ℕ) :
    Matches n (inverseEuler ν n) (primeTerms ν n) := by
  exact Matches.prod _ _ _ fun k hk =>
    Matches.prod _ _ _ fun p _ => match_factor n (mem_Icc.mp hk).1 _

theorem divisor_split (hn : 0 < n) :
    ((Icc 1 n).filter (fun k => k ∣ n)) = insert n (proper n) := by
  ext k
  simp only [mem_filter,mem_Icc,proper,mem_insert,mem_range]
  constructor
  · rintro ⟨⟨hk,hk'⟩,hd⟩
    by_cases he : k = n
    · exact Or.inl he
    have he' := Nat.le_of_dvd (by omega : 0 < n-k) (Nat.dvd_sub hd (dvd_refl k))
    exact Or.inr ⟨by omega,hk,hd,by omega⟩
  · rintro (rfl | ⟨h1,h2,h3,_⟩)
    · exact ⟨⟨hn,le_rfl⟩,dvd_refl _⟩
    · exact ⟨⟨h2,h1.le⟩,h3⟩

theorem primeTerms_coeff (ν : AddChar (Classes r ℓ) ℂ) (hn : 0 < n) :
    (primeTerms ν n).coeff n =
      powerSum ν n 1 + ∑ k ∈ proper n, powerSum ν k (n/k) := by
  have hn' : n ∉ proper n := by simp [proper]
  rw [primeTerms,finsetSum_coeff]
  trans ∑ k ∈ (Icc 1 n).filter (fun k => k ∣ n), powerSum ν k (n/k)
  · rw [sum_filter]
    refine sum_congr rfl fun k hk => ?_
    rw [finsetSum_coeff]
    simp only [contributions_coeff hn (mem_Icc.mp hk).1,sum_ite_irrel,sum_const_zero,powerSum]
  rw [divisor_split hn,sum_insert hn',Nat.div_self hn]

theorem trace_of_inverse_roots (w : InverseRootBound K) : TraceFormula K := by
  intro r hr ℓ ν hν
  obtain ⟨d,α,hd,hα,he⟩ := w r hr ℓ ν hν
  refine ⟨d,α,hd,hα,?_⟩
  intro n hn
  have hh : Matches n (rootsProduct α) (∑ i, contributions n 1 (α i)) :=
    Matches.prod _ _ _ (fun i _ => match_factor n one_pos _)
  have ht := ((matches_euler ν n).mul hh).coeff_zero (he n)
  rw [coeff_add,primeTerms_coeff ν hn,finsetSum_coeff] at ht
  simp only [contributions_coeff hn one_pos,one_dvd,if_true,Nat.cast_one,one_mul,
    Nat.div_one] at ht
  exact eq_neg_of_add_eq_zero_left ht

end
end FunctionFieldSarkozy.Paper.Hayes

namespace FunctionFieldSarkozy
open Filter Paper
variable {K : Type*} [Field K] [Fintype K]

theorem theorem_1_upper_D_of_inverse_roots (h : ringChar K ≠ 2)
    (w : Hayes.InverseRootBound K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (D K N:ℝ) ≤ C * (Fintype.card K : ℝ)^(((N:ℝ)+1)*(11/12+ε)) :=
  theorem_1_upper_D_of_trace h (Hayes.trace_of_inverse_roots w) hε

end FunctionFieldSarkozy
