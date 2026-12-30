import GroupIntersective.RiceCombine
import GroupIntersective.RiceUniform
import GroupIntersective.RiceResults

/-! # Complete sums for the auxiliary polynomials

Assemble the two estimates needed for Lemma 7.4. Below the sifting
threshold use the square-root estimate at every prime. In the
second range use the uniform 1/k saving, including at primes ≤ k.
No condition on the leading coefficient modulo q is required.

For the other estimate in Section 8 we prove the exact conclusion
of Lemma 8.3. A change of variables n = Dm + r would multiply the
leading coefficient by D^k. Expanding each class into additive
characters instead changes only the linear coefficient. The proof
of Lemma 8.2 then uses the allowed X^η to absorb both the small
power in the Weyl estimate and the sieve remainders. -/
noncomputable section
open Polynomial Finset Real
namespace GroupIntersective.Rice

theorem absorb_factors {f : ℤ[X]} {q : ℕ} {ε C U : ℝ} {a : ℤ}
    (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hf : ∏ p ∈ q.primeFactors, factor f p ≤ C*(q:ℝ)^ε) (θ : ℝ)
    (h : ∀ p ∈ q.primeFactors, ∀ n : ℕ, 0 < n → ∀ b : ℤ, IsCoprime b ((p^n:ℕ):ℤ) →
      ‖completeSum f U b (p^n)‖ ≤ factor f p * ((p^n:ℕ):ℝ)^θ) :
    ‖completeSum f U a q‖ ≤ C*(q:ℝ)^(θ+ε) := by
  apply (complete_of_local θ (factor f) (factor_nonneg f) hq ha h).trans
  rw [Real.rpow_add (by positivity),← mul_assoc,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

theorem theorem_B_i (hw : FiniteFieldWeil) {h : ℤ[X]} (hi : IsIntersective h)
    (hk : 2 ≤ h.natDegree) : Theorem_B_i hi := by
  intro ε he
  obtain ⟨C,hC,hcoeff⟩ := uniform_factors hi hk he
  refine ⟨C,hC,?_⟩
  intro ℓ U a q hℓ _ hq ha
  have hf : 2 ≤ (auxiliary hi ℓ).natDegree := by rwa [auxiliary_degree hi hℓ]
  have hL := hcoeff ℓ q hℓ hq
  constructor
  · intro hu
    apply absorb_factors hq ha hL
    intro p hp n hn b hb
    have hpq := Nat.le_of_dvd hq (Nat.mem_primeFactors.mp hp).2.1
    have hpu : (p:ℝ) ≤ U := le_trans (by exact_mod_cast hpq) hu
    rw [← Real.sqrt_eq_rpow]
    exact sifted_factor hw (Nat.prime_of_mem_primeFactors hp) hpu hf hn hb
  · intro _
    apply absorb_factors hq ha hL
    intro p hp n hn b hb
    rw [← auxiliary_degree hi hℓ]
    exact general_factor hw (Nat.prime_of_mem_primeFactors hp) hf hn hb

theorem theorem_1_1_of_weil (hw : FiniteFieldWeil) : Theorem_1_1 :=
  theorem_1_1_of_complete fun _ hi hk _ => theorem_B_i hw hi hk

end GroupIntersective.Rice
