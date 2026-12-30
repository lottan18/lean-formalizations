import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite algebra in the upper-bound construction

This file proves elementary prime-factor estimates and the final finite-sum
reduction in the complete-sum estimate. The truncated Möbius inversion and
its cost bounds are in `Squares.Mobius`. It does not assert the
analytic estimates for the averaged weights or evaluate quadratic Gauss sums.
-/

open scoped BigOperators

namespace Squares.CompleteSum

/-- Factoring a multiplicative divisor sum into its prime-power sums. -/
theorem divisor_sum_euler_product (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, f d) =
      ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), f (p^j) := by
  let g : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f
  have hg : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast.mul hf
  have hg_apply (m : ℕ) : g m = ∑ d ∈ m.divisors, f d := by
    simp only [g, ArithmeticFunction.coe_zeta_mul_apply]
  rw [← hg_apply, hg.multiplicative_factorization g hn]
  change (∏ p ∈ n.factorization.support, g (p^n.factorization p)) = _
  apply Finset.prod_congr n.support_factorization
  intro p hp
  rw [hg_apply, Nat.sum_divisors_prime_pow
    (Nat.prime_of_mem_primeFactors (by simpa only [n.support_factorization] using hp))]

/-- The Möbius-weighted sum at a prime power has just two surviving terms. -/
theorem mobius_prime_power_sum (β : ArithmeticFunction ℝ) (hβ : β 1 = 1)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, (ArithmeticFunction.moebius d : ℝ) * β d) =
      1 - β p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  simp only [pow_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one, hβ, one_mul]
  have hterm : ∀ j : ℕ,
      (ArithmeticFunction.moebius (p ^ (j + 1)) : ℝ) * β (p ^ (j + 1)) =
        if j = 0 then -β p else 0 := by
    intro j
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero j)]
    by_cases hj : j = 0 <;> simp [hj]
  simp_rw [hterm]
  simp
  ring

/-- The exact Euler product used inside the averaged divisor estimate. -/
theorem mobius_divisor_product (β : ArithmeticFunction ℝ) (hβ : β.IsMultiplicative)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * β d) =
      ∏ p ∈ n.primeFactors, (1 - β p) := by
  let f : ArithmeticFunction ℝ :=
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul β
  have hf : f.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul hβ)
  have hf_apply (m : ℕ) : f m =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * β d := by
    simp only [f, ArithmeticFunction.coe_zeta_mul_apply,
      ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply]
  rw [← hf_apply, hf.multiplicative_factorization f hn]
  change (∏ p ∈ n.factorization.support,
    f (p ^ n.factorization p)) = _
  apply Finset.prod_congr n.support_factorization
  intro p hp
  rw [hf_apply]
  apply mobius_prime_power_sum β hβ.map_one
  · exact Nat.prime_of_mem_primeFactors (by simpa only [n.support_factorization] using hp)
  · exact Finsupp.mem_support_iff.mp hp

/-- Complete multiplicativity factors the inner divisor sum at an arbitrary r. -/
theorem mobius_inner_factor (β : ℕ → ℝ)
    (hmul : ∀ r e, β (r * e) = β r * β e) (r h : ℕ) :
    (∑ e ∈ h.divisors, (ArithmeticFunction.moebius e : ℝ) * β (r * e)) =
      β r * (∑ e ∈ h.divisors, (ArithmeticFunction.moebius e : ℝ) * β e) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [hmul]
  ring

/-- In particular, these inner Möbius sums are nonnegative before averaging. -/
theorem mobius_divisor_nonneg (β : ArithmeticFunction ℝ) (hβ : β.IsMultiplicative)
    {n : ℕ} (hn : n ≠ 0) (hsmall : ∀ p ∈ n.primeFactors, β p ≤ 1) :
    0 ≤ ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * β d := by
  rw [mobius_divisor_product β hβ hn]
  exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hsmall p hp))

/-- A geometric factor in the multiplicative divisor-sum estimate. -/
theorem geometric_factor {t β : ℝ} (ht : 1 < t) (hβ : β ≤ 1) (k : ℕ) :
    (1 - β) * (∑ j ∈ Finset.range k, (t⁻¹)^(j+1)) ≤ (1 - β) / (t - 1) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hi : 0 ≤ t⁻¹ := le_of_lt (inv_pos.mpr ht0)
  have hit : t⁻¹ < 1 := (inv_lt_one₀ ht0).mpr ht
  have hs : (∑ j ∈ Finset.range k, (t⁻¹)^(j+1)) ≤ 1 / (t-1) := by
    calc
      (∑ j ∈ Finset.range k, (t⁻¹)^(j+1)) =
          t⁻¹ * ∑ j ∈ Finset.range k, (t⁻¹)^j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp [pow_succ, mul_comm]
      _ ≤ t⁻¹ * (1 / (1 - t⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hi
        simpa using (geom_sum_Ico_le_of_lt_one hi hit (m := 0) (n := k))
      _ = 1 / (t - 1) := by
        field_simp [ht0.ne', sub_ne_zero.mpr ht.ne']
  calc
    (1 - β) * (∑ j ∈ Finset.range k, (t⁻¹)^(j+1)) ≤
        (1 - β) * (1 / (t - 1)) := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hβ)
    _ = (1 - β) / (t - 1) := by ring

/-- The elementary conversion of a nonnegative Euler product to an exponential. -/
theorem product_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    (∏ i ∈ s, (1 + t i)) ≤ Real.exp (∑ i ∈ s, t i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i hi => by linarith [ht i hi])
    (fun i hi => by simpa [add_comm] using Real.add_one_le_exp (t i))

/-- Removing the distinguished term from a complete sum.
The inputs are explicit estimates for the other terms, not a positivity
certificate for the desired conclusion. -/
theorem complete_sum_error {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι)
    (hD : D ∈ s) (z : ι → ℂ) (c w : ι → ℝ) (b K δ ε : ℝ)
    (C E : ℂ) (hzD : z D = 1) (hcD : c D = b)
    (hC : C = (∑ r ∈ s, z r * (c r : ℂ)) + E)
    (hK : 0 ≤ K)
    (hz : ∀ r ∈ s.erase D, ‖z r‖ ≤ K * w r)
    (hc : (∑ r ∈ s.erase D, w r * |c r|) ≤ δ * b)
    (hE : ‖E‖ ≤ ε) :
    ‖C - (b : ℂ)‖ ≤ K * (δ * b) + ε := by
  have hsplit : C - (b : ℂ) = (∑ r ∈ s.erase D, z r * (c r : ℂ)) + E := by
    rw [hC, ← Finset.sum_erase_add _ _ hD, hzD, hcD]
    ring
  rw [hsplit]
  calc
    ‖(∑ r ∈ s.erase D, z r * (c r : ℂ)) + E‖ ≤
        ‖∑ r ∈ s.erase D, z r * (c r : ℂ)‖ + ‖E‖ := norm_add_le _ _
    _ ≤ (∑ r ∈ s.erase D, ‖z r * (c r : ℂ)‖) + ε :=
      add_le_add (norm_sum_le _ _) hE
    _ ≤ (∑ r ∈ s.erase D, K * (w r * |c r|)) + ε := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hz r hr) (abs_nonneg (c r))
    _ = K * (∑ r ∈ s.erase D, w r * |c r|) + ε := by rw [Finset.mul_sum]
    _ ≤ K * (δ * b) + ε := add_le_add_right (mul_le_mul_of_nonneg_left hc hK) ε

end Squares.CompleteSum
