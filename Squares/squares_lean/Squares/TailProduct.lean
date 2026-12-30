import Squares.DivisorBound
import Squares.PrimeEstimates

/-! Elementary bounds for the divisor-completion tail. -/

open Finset
open scoped BigOperators
namespace Squares.TailProduct

noncomputable def absMoebius : ArithmeticFunction ℝ :=
  ⟨fun n => |(ArithmeticFunction.moebius n : ℝ)|, by simp⟩

theorem absMoebius_multiplicative : absMoebius.IsMultiplicative := by
  constructor
  · simp [absMoebius]
  · intro m n h
    change |(ArithmeticFunction.moebius (m * n) : ℝ)| = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
      Int.cast_mul, abs_mul]
    rfl

noncomputable def tailSummand : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * absMoebius).pdiv
    DivisorBound.sqrtArithmetic

theorem tailSummand_apply (n : ℕ) : tailSummand n =
    (1 / Real.sqrt n) * ∑ e ∈ n.divisors, |(ArithmeticFunction.moebius e : ℝ)| := by
  simp only [tailSummand, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.coe_zeta_mul_apply, DivisorBound.sqrtArithmetic_apply]
  change (∑ e ∈ n.divisors, |(ArithmeticFunction.moebius e : ℝ)|) / Real.sqrt n = _
  ring

theorem tailSummand_multiplicative : tailSummand.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_zeta.natCast.mul absMoebius_multiplicative).pdiv
    DivisorBound.sqrtArithmetic_multiplicative

theorem absMoebius_prime_power_sum {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ e ∈ (p ^ k).divisors, |(ArithmeticFunction.moebius e : ℝ)|) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ']
  simp only [pow_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one, abs_one]
  have hterm : ∀ j : ℕ, |(ArithmeticFunction.moebius (p ^ (j + 1)) : ℝ)| =
      if j = 0 then 1 else 0 := by
    intro j
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero j)]
    by_cases hj : j = 0 <;> simp [hj]
  simp_rw [hterm]
  norm_num

theorem tailSummand_nonneg (n : ℕ) : 0 ≤ tailSummand n := by
  rw [tailSummand_apply]
  positivity

theorem tailSummand_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    tailSummand (p ^ k) = 2 * (Real.sqrt p)⁻¹ ^ k := by
  rw [tailSummand_apply, absMoebius_prime_power_sum hp hk, DivisorBound.sqrt_nat_pow]
  simp only [one_div, inv_pow]
  ring

theorem prime_factor_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range (k + 1), tailSummand (p ^ j)) ≤ 1 + 2 / (Real.sqrt p - 1) := by
  have hgap : 1 < Real.sqrt p := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    exact_mod_cast hp.one_lt
  rw [sum_range_succ']
  simp only [pow_zero, tailSummand_multiplicative.map_one]
  have heq : (∑ j ∈ range k, tailSummand (p ^ (j + 1))) =
      2 * ∑ j ∈ range k, (Real.sqrt p)⁻¹ ^ (j + 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    exact tailSummand_prime_pow hp (Nat.succ_ne_zero j)
  rw [heq]
  have h := CompleteSum.geometric_factor (β := (-1 : ℝ)) hgap (by norm_num) k
  norm_num only [show (1 : ℝ) - -1 = 2 by norm_num] at h
  linarith

theorem tail_sum_le_product {D : ℕ} (hD : D ≠ 0) :
    (∑ h ∈ D.divisors, (1 / Real.sqrt h) *
      ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)|) ≤
    ∏ p ∈ D.primeFactors, (1 + 2 / (Real.sqrt p - 1)) := by
  simp_rw [← tailSummand_apply]
  rw [CompleteSum.divisor_sum_euler_product _ tailSummand_multiplicative hD]
  apply prod_le_prod
  · intro p hp
    exact sum_nonneg (fun j hj => tailSummand_nonneg _)
  · intro p hp
    exact prime_factor_le (Nat.prime_of_mem_primeFactors hp) _

theorem local_tail_le {p : ℕ} (hp : p.Prime) :
    2 / (Real.sqrt p - 1) ≤ 8 / Real.sqrt p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.sqrt_nonneg (p : ℝ)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  have hslo : (4 : ℝ) / 3 ≤ Real.sqrt p := by nlinarith
  apply (div_le_div_iff₀ (by linarith : 0 < Real.sqrt p - 1)
    (by linarith : 0 < Real.sqrt p)).mpr
  nlinarith

theorem prime_inv_sqrt_sum_le (s : Finset ℕ) {L : ℝ} (hL : 0 < L)
    (hprime : ∀ p ∈ s, p.Prime) (hlogsum : ∑ p ∈ s, Real.log p ≤ L) :
    (∑ p ∈ s, 1 / Real.sqrt p) ≤
      ((2 * Real.log 4 + 1) / Real.log 2) * Real.sqrt L := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  let lo := s.filter (fun p : ℕ => (p : ℝ) ≤ L)
  let hi := s.filter (fun p : ℕ => ¬ (p : ℝ) ≤ L)
  have hp_log (p : ℕ) (hp : p ∈ s) : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (hprime p hp).two_le)
  have hlo : (∑ p ∈ lo, 1 / Real.sqrt p) ≤
      (2 * Real.log 4 / Real.log 2) * Real.sqrt L := by
    have hcheb := PrimeEstimates.sum_prime_log_div_sqrt_le_of_le lo
      (Real.sqrt_nonneg L)
      (fun p hp => hprime p (mem_filter.mp hp).1)
      (fun p hp => by rw [Real.sq_sqrt hL.le]; exact (mem_filter.mp hp).2)
    calc
      _ ≤ (∑ p ∈ lo, Real.log p / Real.sqrt p) / Real.log 2 := by
        rw [sum_div]
        apply sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p (mem_filter.mp hp).1).pos
        apply (le_div_iff₀ hlog2).mpr
        rw [one_div, mul_comm, ← div_eq_mul_inv,
          div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hp0)]
        exact hp_log p (mem_filter.mp hp).1
      _ ≤ (2 * Real.log 4 * Real.sqrt L) / Real.log 2 :=
        div_le_div_of_nonneg_right hcheb hlog2.le
      _ = _ := by ring
  have hhi : (∑ p ∈ hi, 1 / Real.sqrt p) ≤ Real.sqrt L / Real.log 2 := by
    have hsum : (∑ p ∈ hi, Real.log p) ≤ L := by
      apply le_trans _ hlogsum
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p hp _ => Real.log_natCast_nonneg p)
    calc
      _ ≤ (∑ p ∈ hi, Real.log p) / (Real.log 2 * Real.sqrt L) := by
        rw [sum_div]
        apply sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p (mem_filter.mp hp).1).pos
        have hsp : Real.sqrt L ≤ Real.sqrt p := Real.sqrt_le_sqrt
          (le_of_lt (lt_of_not_ge (mem_filter.mp hp).2))
        apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hp0) (mul_pos hlog2 hsL)).mpr
        calc
          _ = Real.log 2 * Real.sqrt L := by ring
          _ ≤ Real.log p * Real.sqrt p :=
            mul_le_mul (hp_log p (mem_filter.mp hp).1) hsp (Real.sqrt_nonneg L)
              (Real.log_natCast_nonneg p)
      _ ≤ L / (Real.log 2 * Real.sqrt L) :=
        div_le_div_of_nonneg_right hsum (mul_pos hlog2 hsL).le
      _ = Real.sqrt L / Real.log 2 := by
        field_simp
        nlinarith [Real.sq_sqrt hL.le]
  have hsplit : (∑ p ∈ lo, 1 / Real.sqrt p) + (∑ p ∈ hi, 1 / Real.sqrt p) =
      ∑ p ∈ s, 1 / Real.sqrt p := sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit]
  calc
    _ ≤ (2 * Real.log 4 / Real.log 2) * Real.sqrt L + Real.sqrt L / Real.log 2 :=
      add_le_add hlo hhi
    _ = _ := by ring

noncomputable def tailConstant : ℝ := 8 * ((2 * Real.log 4 + 1) / Real.log 2)

theorem tailConstant_pos : 0 < tailConstant := by
  unfold tailConstant
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  positivity

theorem tail_product_le_exp {D : ℕ} (hD : 1 < D) :
    (∏ p ∈ D.primeFactors, (1 + 2 / (Real.sqrt p - 1))) ≤
      Real.exp (tailConstant * Real.sqrt (Real.log D)) := by
  have hD0 : 0 < D := by omega
  have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast hD)
  apply (CompleteSum.product_one_add_le_exp_sum D.primeFactors
    (fun p => 2 / (Real.sqrt p - 1)) (fun p hp => by
      have h : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
      exact div_nonneg (by norm_num) (sub_nonneg.mpr h.le))).trans
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ p ∈ D.primeFactors, 8 / Real.sqrt p :=
      sum_le_sum (fun p hp => local_tail_le (Nat.prime_of_mem_primeFactors hp))
    _ = 8 * ∑ p ∈ D.primeFactors, 1 / Real.sqrt p := by rw [mul_sum]; congr 1; funext p; ring
    _ ≤ 8 * (((2 * Real.log 4 + 1) / Real.log 2) * Real.sqrt (Real.log D)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact prime_inv_sqrt_sum_le D.primeFactors hlogD
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
        (PrimeEstimates.sum_log_prime_divisors_le D.primeFactors hD0
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (fun p hp => (Nat.mem_primeFactors.mp hp).2.1))
    _ = _ := by unfold tailConstant; ring

theorem tail_sum_le_exp {D : ℕ} (hD : 1 < D) :
    (∑ h ∈ D.divisors, (1 / Real.sqrt h) *
      ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)|) ≤
    Real.exp (tailConstant * Real.sqrt (Real.log D)) :=
  (tail_sum_le_product (by omega)).trans (tail_product_le_exp hD)

theorem tail_sum_le_exp_of_ne_zero {D : ℕ} (hD : D ≠ 0) :
    (∑ h ∈ D.divisors, (1 / Real.sqrt h) *
      ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)|) ≤
    Real.exp (tailConstant * Real.sqrt (Real.log D)) := by
  by_cases h : D = 1
  · simp [h]
  · exact tail_sum_le_exp (by omega)

end Squares.TailProduct
