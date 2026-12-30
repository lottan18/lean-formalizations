import Squares.CompleteSum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# The multiplicative divisor estimate

This file proves the finite Euler-product bound in the manuscript's
multiplicative-divisor-bound lemma, including the complementary-divisor
reindexing. All geometric series here are finite.
-/

open Finset
open scoped BigOperators

namespace Squares.DivisorBound

noncomputable def sqrtArithmetic : ArithmeticFunction ℝ :=
  ⟨fun n => Real.sqrt n, by simp⟩

@[simp] theorem sqrtArithmetic_apply (n : ℕ) : sqrtArithmetic n = Real.sqrt n := rfl

theorem sqrtArithmetic_multiplicative : sqrtArithmetic.IsMultiplicative := by
  constructor
  · simp
  · intro m n _
    simp [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]

theorem sqrt_nat_pow (n k : ℕ) : Real.sqrt (n ^ k : ℕ) = Real.sqrt n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [pow_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (n ^ k)), ih]

theorem completely_multiplicative_pow (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n) (n k : ℕ) :
    β (n ^ k) = β n ^ k := by
  induction k with
  | zero => simp [hβ1]
  | succ k ih => rw [pow_succ, hmul, ih, pow_succ]

theorem positive_of_prime_positive (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n)
    (hpos : ∀ p, p.Prime → 0 < β p) {n : ℕ} (hn : n ≠ 0) : 0 < β n := by
  have hβ : β.IsMultiplicative := ⟨hβ1, fun {_ _} _ => hmul _ _⟩
  rw [hβ.multiplicative_factorization β hn]
  change 0 < ∏ p ∈ n.factorization.support, β (p ^ n.factorization p)
  apply Finset.prod_pos
  intro p hp
  rw [completely_multiplicative_pow β hβ1 hmul]
  exact pow_pos (hpos p (Nat.prime_of_mem_primeFactors
    (by simpa only [n.support_factorization] using hp))) _

/-- The normalized divisor summand, with its canonical value zero at zero. -/
noncomputable def normalizedSummand (β : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul β).pdiv
      (sqrtArithmetic.pmul β)

theorem normalizedSummand_apply (β : ArithmeticFunction ℝ) (n : ℕ) :
    normalizedSummand β n =
      (∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℝ) * β e) /
        (Real.sqrt n * β n) := by
  rw [normalizedSummand, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.coe_zeta_mul_apply]
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply,
    sqrtArithmetic_apply]

theorem normalizedSummand_multiplicative (β : ArithmeticFunction ℝ)
    (hβ : β.IsMultiplicative) : (normalizedSummand β).IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul hβ)).pdiv
      (sqrtArithmetic_multiplicative.pmul hβ)

theorem normalizedSummand_prime_pow (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    normalizedSummand β (p ^ k) = (1 - β p) / (Real.sqrt p * β p) ^ k := by
  rw [normalizedSummand_apply, CompleteSum.mobius_prime_power_sum β hβ1 hp hk,
    sqrt_nat_pow, completely_multiplicative_pow β hβ1 hmul, mul_pow]

theorem normalizedSummand_nonneg (β : ArithmeticFunction ℝ) (hβ : β.IsMultiplicative)
    (hpos : ∀ n, n ≠ 0 → 0 < β n) (hsmall : ∀ p, p.Prime → β p ≤ 1)
    {n : ℕ} (hn : n ≠ 0) : 0 ≤ normalizedSummand β n := by
  rw [normalizedSummand_apply]
  apply div_nonneg
  · exact CompleteSum.mobius_divisor_nonneg β hβ hn
      (fun p hp => hsmall p (Nat.prime_of_mem_primeFactors hp))
  · exact mul_nonneg (Real.sqrt_nonneg _) (hpos n hn).le

/-- The finite local factor is bounded by the geometric factor in the paper. -/
theorem prime_power_factor_le (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n) {p : ℕ} (hp : p.Prime)
    (hsmall : β p ≤ 1) (hgap : 1 < Real.sqrt p * β p) (k : ℕ) :
    (∑ j ∈ range (k + 1), normalizedSummand β (p ^ j)) ≤
      1 + (1 - β p) / (Real.sqrt p * β p - 1) := by
  have hβ : β.IsMultiplicative := ⟨hβ1, fun {_ _} _ => hmul _ _⟩
  rw [sum_range_succ']
  simp only [pow_zero, (normalizedSummand_multiplicative β hβ).map_one]
  have hs : (∑ j ∈ range k, normalizedSummand β (p ^ (j + 1))) =
      (1 - β p) * ∑ j ∈ range k, ((Real.sqrt p * β p)⁻¹) ^ (j + 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [normalizedSummand_prime_pow β hβ1 hmul hp (Nat.succ_ne_zero j)]
    rw [div_eq_mul_inv, inv_pow]
  rw [hs]
  have := CompleteSum.geometric_factor hgap hsmall k
  linarith

/-- The complete finite divisor sum, factored over all primes dividing `D`. -/
theorem normalized_divisor_sum_le (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n)
    (hpos : ∀ n, n ≠ 0 → 0 < β n) (hsmall : ∀ p, p.Prime → β p ≤ 1)
    {D : ℕ} (hD : D ≠ 0) (hgap : ∀ p ∈ D.primeFactors, 1 < Real.sqrt p * β p) :
    (∑ h ∈ D.divisors, normalizedSummand β h) ≤
      ∏ p ∈ D.primeFactors, (1 + (1 - β p) / (Real.sqrt p * β p - 1)) := by
  have hβ : β.IsMultiplicative := ⟨hβ1, fun {_ _} _ => hmul _ _⟩
  rw [CompleteSum.divisor_sum_euler_product _ (normalizedSummand_multiplicative β hβ) hD]
  apply prod_le_prod
  · intro p hp
    apply sum_nonneg
    intro j hj
    exact normalizedSummand_nonneg β hβ hpos hsmall
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  · intro p hp
    exact prime_power_factor_le β hβ1 hmul (Nat.prime_of_mem_primeFactors hp)
      (hsmall p (Nat.prime_of_mem_primeFactors hp)) (hgap p hp) _

/-- Subtracting the divisor one gives precisely the normalized proper sum. -/
theorem normalized_proper_divisor_sum_le (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n)
    (hpos : ∀ n, n ≠ 0 → 0 < β n) (hsmall : ∀ p, p.Prime → β p ≤ 1)
    {D : ℕ} (hD : D ≠ 0) (hgap : ∀ p ∈ D.primeFactors, 1 < Real.sqrt p * β p) :
    (∑ h ∈ D.divisors.erase 1, normalizedSummand β h) ≤
      (∏ p ∈ D.primeFactors, (1 + (1 - β p) / (Real.sqrt p * β p - 1))) - 1 := by
  have hβ : β.IsMultiplicative := ⟨hβ1, fun {_ _} _ => hmul _ _⟩
  have h := normalized_divisor_sum_le β hβ1 hmul hpos hsmall hD hgap
  rw [← sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd D, hD⟩),
    (normalizedSummand_multiplicative β hβ).map_one] at h
  linarith

/-- One summand after the change of variables `h = D/r`. -/
theorem complementary_divisor_term (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n)
    (hpos : ∀ n, n ≠ 0 → 0 < β n) (hsmall : ∀ p, p.Prime → β p ≤ 1)
    {D r : ℕ} (hr : r ∈ D.divisors) :
    Real.sqrt ((r : ℝ) / D) *
        |∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) * β (r * e)| =
      β D * normalizedSummand β (D / r) := by
  have hr0 := Nat.pos_of_mem_divisors hr
  obtain ⟨hrD, hD⟩ := Nat.mem_divisors.mp hr
  have hD0 := Nat.pos_of_ne_zero hD
  have hDr0 : 0 < D / r := Nat.div_pos (Nat.le_of_dvd hD0 hrD) hr0
  have hβ : β.IsMultiplicative := ⟨hβ1, fun {_ _} _ => hmul _ _⟩
  have hm0 := CompleteSum.mobius_divisor_nonneg β hβ hDr0.ne'
    (fun p hp => hsmall p (Nat.prime_of_mem_primeFactors hp))
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDrR : (0 : ℝ) < (D / r : ℕ) := by exact_mod_cast hDr0
  have hcast : (D / r : ℕ) = (D : ℝ) / r := by
    apply (eq_div_iff hrR.ne').mpr
    exact_mod_cast (Nat.div_mul_cancel hrD)
  have hs : Real.sqrt ((r : ℝ) / D) = 1 / Real.sqrt (D / r : ℕ) := by
    rw [hcast, Real.sqrt_div hrR.le, Real.sqrt_div hDR.le]
    field_simp [(Real.sqrt_pos.mpr hrR).ne', (Real.sqrt_pos.mpr hDR).ne']
  have hbD : β D = β r * β (D / r) := by
    rw [← hmul, Nat.mul_div_cancel' hrD]
  rw [CompleteSum.mobius_inner_factor _ hmul,
    abs_of_nonneg (mul_nonneg (hpos r hr0.ne').le hm0), hs,
    normalizedSummand_apply, hbD]
  field_simp [(Real.sqrt_pos.mpr hDrR).ne', (hpos (D / r) hDr0.ne').ne']
  ring

/-- The complementary-divisor reindexing, including the distinguished divisor. -/
theorem complementary_divisor_sum (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n)
    (hpos : ∀ n, n ≠ 0 → 0 < β n) (hsmall : ∀ p, p.Prime → β p ≤ 1)
    (D : ℕ) :
    (∑ r ∈ D.divisors, Real.sqrt ((r : ℝ) / D) *
        |∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) * β (r * e)|) =
      β D * ∑ h ∈ D.divisors, normalizedSummand β h := by
  calc
    _ = ∑ r ∈ D.divisors, β D * normalizedSummand β (D / r) := by
      apply sum_congr rfl
      intro r hr
      exact complementary_divisor_term β hβ1 hmul hpos hsmall hr
    _ = _ := by rw [← mul_sum, Nat.sum_div_divisors D (normalizedSummand β)]

/-- The same change of variables after removing `r = D` and `h = 1`. -/
theorem complementary_proper_divisor_sum (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n)
    (hpos : ∀ n, n ≠ 0 → 0 < β n) (hsmall : ∀ p, p.Prime → β p ≤ 1)
    {D : ℕ} (hD : D ≠ 0) :
    (∑ r ∈ D.divisors.erase D, Real.sqrt ((r : ℝ) / D) *
        |∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) * β (r * e)|) =
      β D * ∑ h ∈ D.divisors.erase 1, normalizedSummand β h := by
  have hβ : β.IsMultiplicative := ⟨hβ1, fun {_ _} _ => hmul _ _⟩
  have h := complementary_divisor_sum β hβ1 hmul hpos hsmall D
  have hone := (normalizedSummand_multiplicative β hβ).map_one
  have hterm := complementary_divisor_term β hβ1 hmul hpos hsmall
    (Nat.mem_divisors_self D hD)
  rw [← sum_erase_add D.divisors (fun r => Real.sqrt ((r : ℝ) / D) *
    |∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) * β (r * e)|)
    (Nat.mem_divisors_self D hD), hterm,
    Nat.div_self (Nat.pos_of_ne_zero hD), hone, mul_one,
    ← sum_erase_add D.divisors (normalizedSummand β)
      (Nat.mem_divisors.mpr ⟨one_dvd D, hD⟩), hone] at h
  nlinarith only [h]

theorem proper_divisors_filter_eq_erase (D : ℕ) :
    D.divisors.filter (fun r => r < D) = D.divisors.erase D := by
  ext r
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hr, hlt⟩
    exact ⟨hlt.ne, hr⟩
  · rintro ⟨hne, hr⟩
    refine ⟨hr, ?_⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2)
      (Nat.mem_divisors.mp hr).1
    omega

/-- The manuscript's multiplicative divisor bound, with the actual Möbius sum,
real square-root factor, and finite prime product. -/
theorem multiplicative_divisor_bound (β : ArithmeticFunction ℝ) (hβ1 : β 1 = 1)
    (hmul : ∀ m n, β (m * n) = β m * β n)
    (hpos : ∀ p, p.Prime → 0 < β p) (hsmall : ∀ p, p.Prime → β p ≤ 1)
    {D : ℕ} (hD : 0 < D) (hgap : ∀ p ∈ D.primeFactors, 1 < Real.sqrt p * β p) :
    (∑ r ∈ D.divisors.filter (fun r => r < D), Real.sqrt ((r : ℝ) / D) *
        |∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) * β (r * e)|) ≤
      β D * ((∏ p ∈ D.primeFactors,
        (1 + (1 - β p) / (Real.sqrt p * β p - 1))) - 1) := by
  have hpos' : ∀ n, n ≠ 0 → 0 < β n :=
    fun _ hn => positive_of_prime_positive β hβ1 hmul hpos hn
  rw [proper_divisors_filter_eq_erase,
    complementary_proper_divisor_sum β hβ1 hmul hpos' hsmall hD.ne']
  exact mul_le_mul_of_nonneg_left
    (normalized_proper_divisor_sum_le β hβ1 hmul hpos' hsmall hD.ne' hgap)
    (hpos' D hD.ne').le

end Squares.DivisorBound
