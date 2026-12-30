import Progressions.EulerExpandIntegral

/-! The finite Euler product identity for the main term. The choice
of the finite prime set is arbitrary as soon as it contains all primes ≤ R. -/
open Finset MeasureTheory
open scoped SchwartzMap
noncomputable section
namespace Progressions.Selberg
variable {α : Type} [Fintype α] [DecidableEq α] {P : Finset ℕ}
  {χ : ℝ → ℝ} {ψ : 𝓢(ℝ, ℂ)} {R : ℝ}

def integrand (P : Finset ℕ) (ψ : 𝓢(ℝ, ℂ)) (W b : ℕ) (R : ℝ)
    (h : α → ℤ) (t : α → ℝ × ℝ) :=
  (scale W R : ℂ)^Fintype.card α * kernel ψ t *
    euler P W b h (leftZ R t) (rightZ R t)

omit [Fintype α] in
lemma divisors_pos (hp : ∀ p ∈ P, Nat.Prime p) (f : Allocation P α) (i : α) :
    0 < (divisors f i).1 ∧ 0 < (divisors f i).2 :=
  ⟨value_pos hp _ i,value_pos hp _ i⟩

lemma integrand_eq (hp : ∀ p ∈ P, Nat.Prime p) (ψ : 𝓢(ℝ, ℂ)) (W b : ℕ)
    (R : ℝ) (h : α → ℤ) (t : α → ℝ × ℝ) :
    integrand P ψ W b R h t = (scale W R : ℂ)^Fintype.card α *
      ∑ f : Allocation P α, (kernel ψ t * transform (divisors f) (leftZ R t) (rightZ R t)) *
        (density W b h (divisors f) : ℂ) := by
  rw [integrand,mul_assoc,euler_eq_sum hp,mul_sum]
  simp only [mul_assoc]

theorem integrand_integrable (ψ : 𝓢(ℝ, ℂ)) (hr : 1 < R)
    (hp : ∀ p ∈ P, Nat.Prime p) (W b : ℕ) (h : α → ℤ) :
    Integrable (integrand P ψ W b R h) := by
  change Integrable (fun t => integrand P ψ W b R h t)
  simp_rw [integrand_eq hp]
  exact (integrable_finsetSum _ fun f _ =>
    (transform_integrable ψ hr (divisors_pos hp f)).mul_const _).const_mul _

theorem main_eq_integral (hχ : Cutoff χ) (hi : Inversion χ ψ) (hr : 1 < R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hc : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ R → p ∈ P)
    (W b : ℕ) (h : α → ℤ) :
    (main χ W b R h : ℂ) = ∫ t : α → ℝ × ℝ, integrand P ψ W b R h t := by
  simp_rw [integrand_eq hp]
  rw [main,← sum_allocations hχ hr hp hc,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_sum,integral_const_mul,integral_finsetSum _ (fun f _ =>
      (transform_integrable ψ hr (divisors_pos hp f)).mul_const _)]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  rw [Complex.ofReal_mul,integral_mul_const,integral_transform hi hr (divisors_pos hp f)]

end Progressions.Selberg
