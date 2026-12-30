import Squares.Weights
import Squares.DivisorBound
import Squares.PrimeEstimates

/-!
# The actual arithmetic weights

The smooth and rough logarithms are defined directly from the prime factorization.
Thus their sum is `log n`, and they are additive on products of positive integers.
The resulting arithmetic function is the manuscript's completely multiplicative
family, and `averagedWeight` is its stated Beta-density average.
-/

open Finset
open scoped BigOperators

namespace Squares.ArithmeticWeights

noncomputable def smallLog (Y : ℝ) (n : ℕ) : ℝ :=
  n.factorization.sum fun p k => if (p : ℝ) ≤ Y ^ 2 then (k : ℝ) * Real.log p else 0

noncomputable def largeLog (Y : ℝ) (n : ℕ) : ℝ :=
  n.factorization.sum fun p k => if (p : ℝ) ≤ Y ^ 2 then 0 else (k : ℝ) * Real.log p

@[simp] theorem smallLog_one (Y : ℝ) : smallLog Y 1 = 0 := by simp [smallLog]
@[simp] theorem largeLog_one (Y : ℝ) : largeLog Y 1 = 0 := by simp [largeLog]

theorem smallLog_nonneg (Y : ℝ) (n : ℕ) : 0 ≤ smallLog Y n := by
  unfold smallLog Finsupp.sum
  apply sum_nonneg
  intro p hp
  dsimp only
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact le_rfl

theorem largeLog_nonneg (Y : ℝ) (n : ℕ) : 0 ≤ largeLog Y n := by
  unfold largeLog Finsupp.sum
  apply sum_nonneg
  intro p hp
  dsimp only
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem smallLog_add_largeLog (Y : ℝ) (n : ℕ) :
    smallLog Y n + largeLog Y n = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  unfold smallLog largeLog
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro p hp
  dsimp only
  split_ifs <;> simp

theorem smallLog_mul (Y : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smallLog Y (m * n) = smallLog Y m + smallLog Y n := by
  unfold smallLog
  rw [Nat.factorization_mul hm hn]
  apply Finsupp.sum_add_index
  · intro p hp
    simp
  · intro p hp i j
    split_ifs <;> simp [Nat.cast_add, add_mul]

theorem largeLog_mul (Y : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    largeLog Y (m * n) = largeLog Y m + largeLog Y n := by
  unfold largeLog
  rw [Nat.factorization_mul hm hn]
  apply Finsupp.sum_add_index
  · intro p hp
    simp
  · intro p hp i j
    split_ifs <;> simp [Nat.cast_add, add_mul]

theorem smallLog_prime (Y : ℝ) {p : ℕ} (hp : p.Prime) :
    smallLog Y p = if (p : ℝ) ≤ Y ^ 2 then Real.log p else 0 := by
  simp [smallLog, hp.factorization]

theorem largeLog_prime (Y : ℝ) {p : ℕ} (hp : p.Prime) :
    largeLog Y p = if (p : ℝ) ≤ Y ^ 2 then 0 else Real.log p := by
  simp [largeLog, hp.factorization]

/-- The paper's beta family, with value zero at the unused integer zero. -/
noncomputable def beta (c Y u : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else
    Weights.beta ((c / Y) * smallLog Y n) (largeLog Y n / (2 * Real.log Y)) u,
    by simp⟩

theorem beta_apply {n : ℕ} (hn : n ≠ 0) (c Y u : ℝ) :
    beta c Y u n =
      Weights.beta ((c / Y) * smallLog Y n) (largeLog Y n / (2 * Real.log Y)) u := by
  simp [beta, hn]

@[simp] theorem beta_one (c Y u : ℝ) : beta c Y u 1 = 1 := by
  simp [beta, Weights.beta]

theorem beta_mul (c Y u : ℝ) (m n : ℕ) :
    beta c Y u (m * n) = beta c Y u m * beta c Y u n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [beta_apply (mul_ne_zero hm hn), beta_apply hm, beta_apply hn,
    smallLog_mul Y hm hn, largeLog_mul Y hm hn, mul_add, add_div, Weights.beta_add]

theorem beta_multiplicative (c Y u : ℝ) : (beta c Y u).IsMultiplicative :=
  ⟨beta_one c Y u, fun {_ _} _ => beta_mul c Y u _ _⟩

theorem beta_pos {n : ℕ} (hn : n ≠ 0) (c Y u : ℝ) : 0 < beta c Y u n := by
  rw [beta_apply hn]
  exact Weights.beta_pos _ _ _

theorem beta_le_one {c Y u : ℝ} (hc : 0 ≤ c) (hY : 1 < Y) (hu : 0 ≤ u)
    {n : ℕ} (hn : n ≠ 0) : beta c Y u n ≤ 1 := by
  rw [beta_apply hn]
  apply Weights.beta_le_one
  · exact mul_nonneg (div_nonneg hc (zero_lt_one.trans hY).le) (smallLog_nonneg Y n)
  · exact div_nonneg (largeLog_nonneg Y n) (mul_nonneg (by norm_num) (Real.log_pos hY).le)
  · exact hu

noncomputable def primeRate (c Y u : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ Y ^ 2 then c / Y else u / (2 * Real.log Y)

theorem beta_prime (c Y u : ℝ) {p : ℕ} (hp : p.Prime) :
    beta c Y u p = Real.exp (-(primeRate c Y u p) * Real.log p) := by
  rw [beta_apply hp.ne_zero, Weights.beta, smallLog_prime Y hp, largeLog_prime Y hp]
  unfold primeRate
  split_ifs <;> congr 1 <;> ring

theorem continuous_beta (c Y : ℝ) (n : ℕ) : Continuous (fun u => beta c Y u n) := by
  by_cases hn : n = 0
  · simp only [hn, map_zero]
    exact continuous_const
  · simp only [beta_apply hn]
    exact Weights.continuous_beta _ _

/-- The actual divisibility weights `b_d`. -/
noncomputable def averagedWeight (c Y : ℝ) (n : ℕ) : ℝ :=
  Weights.average (c * Y) (fun u => beta c Y u n)

theorem averagedWeight_eq (c Y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    averagedWeight c Y n = Weights.average (c * Y)
      (Weights.beta ((c / Y) * smallLog Y n) (largeLog Y n / (2 * Real.log Y))) := by
  simp only [averagedWeight, beta_apply hn]

@[simp] theorem averagedWeight_one {c Y : ℝ} (hc : 0 < c) (hY : 1 < Y) :
    averagedWeight c Y 1 = 1 := by
  simp only [averagedWeight, beta_one]
  exact Weights.average_one (mul_pos hc (zero_lt_one.trans hY))

theorem averagedWeight_bounds {c Y : ℝ} (hc : 0 < c) (hY : 1 < Y)
    {n : ℕ} (hn : n ≠ 0) : 0 < averagedWeight c Y n ∧ averagedWeight c Y n ≤ 1 := by
  rw [averagedWeight_eq c Y hn]
  apply Weights.average_beta_bounds (mul_pos hc (zero_lt_one.trans hY))
  · exact mul_nonneg (div_nonneg hc.le (zero_lt_one.trans hY).le) (smallLog_nonneg Y n)
  · exact div_nonneg (largeLog_nonneg Y n) (mul_nonneg (by norm_num) (Real.log_pos hY).le)

/-- Once the rough-part decay rate reaches the smooth-part rate, the full
weight is bounded by the common power of `n`. -/
theorem beta_le_power {c Y u : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hrate : c / Y ≤ u / (2 * Real.log Y)) :
    beta c Y u n ≤ (n : ℝ) ^ (-(c / Y)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [beta_apply hn, Weights.beta, Real.rpow_def_of_pos hnR]
  apply Real.exp_le_exp.mpr
  rw [← smallLog_add_largeLog Y n]
  have h := mul_le_mul_of_nonneg_right hrate (largeLog_nonneg Y n)
  ring_nf at h ⊢
  linarith only [h]

/-- A fully arithmetic form of the tail split, before inserting `H` and `Y`. -/
theorem averagedWeight_tail_split {c Y t : ℝ} (hc : 0 < c) (hY : 1 < Y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hrate : c / Y ≤ t / (2 * Real.log Y))
    {n : ℕ} (hn : n ≠ 0) :
    averagedWeight c Y n ≤ t ^ (c * Y) + (n : ℝ) ^ (-(c / Y)) := by
  unfold averagedWeight
  apply Weights.average_tail_split (mul_pos hc (zero_lt_one.trans hY)) ht0 ht1
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (continuous_beta c Y n)
  · intro u hu
    exact beta_le_one hc.le hY hu.1 hn
  · intro u hu
    apply beta_le_power hn
    exact hrate.trans (div_le_div_of_nonneg_right hu.1 (mul_nonneg (by norm_num) (Real.log_pos hY).le))

/-- The exact tail bound in the manuscript, with its two eventual parameter
inequalities written explicitly instead of an unspecified large-H condition. -/
theorem averagedWeight_tail {c Y H : ℝ} (hc : 0 < c) (hY : 1 < Y) (hH : 1 < H)
    (hrate : c / Y ≤ Y ^ (-(1 / 2 : ℝ)) / (2 * Real.log Y))
    (hbalance : Real.log H / (8 * Y) ≤ (Y / 2) * Real.log Y)
    {n : ℕ} (hn : H ^ (1 / 8 : ℝ) < (n : ℝ)) :
    averagedWeight c Y n ≤ 2 * H ^ (-c / (8 * Y)) := by
  have hY0 : 0 < Y := zero_lt_one.trans hY
  have hH0 : 0 < H := zero_lt_one.trans hH
  have ht0 := Real.rpow_pos_of_pos hY0 (-(1 / 2 : ℝ))
  have ht1 : Y ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hY.le (by norm_num)
  have hn0R : (0 : ℝ) < n := (Real.rpow_pos_of_pos hH0 _).trans hn
  have hn0 : n ≠ 0 := by exact_mod_cast hn0R.ne'
  have htail := averagedWeight_tail_split hc hY ht0.le ht1 hrate hn0
  have hfirst : (Y ^ (-(1 / 2 : ℝ))) ^ (c * Y) ≤ H ^ (-c / (8 * Y)) := by
    rw [Real.rpow_def_of_pos ht0, Real.log_rpow hY0, Real.rpow_def_of_pos hH0]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hbalance hc.le
    ring_nf at h ⊢
    linarith only [h]
  have hsecond : (n : ℝ) ^ (-(c / Y)) ≤ H ^ (-c / (8 * Y)) := by
    calc
      (n : ℝ) ^ (-(c / Y)) ≤ (H ^ (1 / 8 : ℝ)) ^ (-(c / Y)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hH0 _) hn.le (neg_nonpos.mpr (div_nonneg hc.le hY0.le))
      _ = H ^ (-c / (8 * Y)) := by
        rw [← Real.rpow_mul hH0.le]
        congr 1
        ring
  linarith

/-- The rough-part logarithm includes each large prime with its multiplicity. -/
theorem largeLog_eq_sum (Y : ℝ) (n : ℕ) :
    largeLog Y n = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y ^ 2 < (p : ℝ)),
      (n.factorization p : ℝ) * Real.log p := by
  simp only [largeLog, Finsupp.sum, n.support_factorization, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : (p : ℝ) ≤ Y ^ 2
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem sum_large_prime_logs_le (Y : ℝ) (n : ℕ) :
    (∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y ^ 2 < (p : ℝ)), Real.log p) ≤
      largeLog Y n := by
  rw [largeLog_eq_sum]
  apply sum_le_sum
  intro p hp
  have hpf := (mem_filter.mp hp).1
  have hsupport : p ∈ n.factorization.support := by simpa only [n.support_factorization] using hpf
  have hv : (1 : ℝ) ≤ n.factorization p := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsupport))
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg p) hv

theorem primeRate_le_quarter {c Y u : ℝ} (hc : c ≤ 1 / 2) (hY : 2 ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hu : u ≤ 1) (p : ℕ) : primeRate c Y u p ≤ 1 / 4 := by
  have hY0 : 0 < Y := by linarith
  have hlog0 : 0 < Real.log Y := by linarith
  unfold primeRate
  split_ifs
  · apply (div_le_iff₀ hY0).mpr
    linarith
  · apply (div_le_iff₀ (mul_pos (by norm_num) hlog0)).mpr
    linarith

theorem beta_prime_gap {c Y u : ℝ} (hc : c ≤ 1 / 2) (hY : 2 ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hu : u ≤ 1) {p : ℕ} (hp : p.Prime) :
    1 < Real.sqrt p * beta c Y u p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : Real.exp (-(primeRate c Y u p) * Real.log p) =
      (p : ℝ) ^ (-(primeRate c Y u p)) := by
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    ring
  rw [beta_prime c Y u hp, hpow]
  exact PrimeEstimates.sqrt_mul_rpow_gt_one (by exact_mod_cast hp.two_le)
    (primeRate_le_quarter hc hY hlog hu p)

theorem prime_loss_eq (c Y u : ℝ) {p : ℕ} (hp : p.Prime) :
    (1 - beta c Y u p) / (Real.sqrt p * beta c Y u p - 1) =
      PrimeEstimates.localLoss p (primeRate c Y u p) := by
  rw [PrimeEstimates.localLoss_eq_exp _ _ (by exact_mod_cast hp.pos), beta_prime c Y u hp]

noncomputable def primeError (c Y u : ℝ) (D : ℕ) : ℝ :=
  ∑ p ∈ D.primeFactors, PrimeEstimates.localLoss p (primeRate c Y u p)

theorem primeError_le {c Y u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hY : 2 ≤ Y) (hlog : 2 ≤ Real.log Y) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (D : ℕ) :
    primeError c Y u D ≤ PrimeEstimates.primeConstant * c +
      (PrimeEstimates.primeConstant / Y) * (largeLog Y D / (2 * Real.log Y)) * u := by
  have heq : primeError c Y u D =
      (∑ p ∈ D.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y ^ 2),
        PrimeEstimates.localLoss p (c / Y)) +
      (∑ p ∈ D.primeFactors.filter (fun p : ℕ => Y ^ 2 < (p : ℝ)),
        PrimeEstimates.localLoss p (u / (2 * Real.log Y))) := by
    simp only [primeError, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases h : (p : ℝ) ≤ Y ^ 2
    · simp [primeRate, h, not_lt.mpr h]
    · simp [primeRate, h, lt_of_not_ge h]
  rw [heq]
  have h := PrimeEstimates.small_large_prime_loss_sum_le_of_sum_log_le
    (D.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y ^ 2))
    (D.primeFactors.filter (fun p : ℕ => Y ^ 2 < (p : ℝ)))
    hY hlog hc0 hc1 hu0 hu1
    (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2)
    (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2.le)
    (sum_large_prime_logs_le Y D)
  convert h using 1
  ring

/-- The multiplicative divisor estimate with all prime errors evaluated for
the actual small/large-prime beta family. -/
theorem beta_divisor_bound {c Y u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hY : 2 ≤ Y) (hlog : 2 ≤ Real.log Y) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {D : ℕ} (hD : 0 < D) :
    (∑ r ∈ D.divisors.filter (fun r => r < D), Real.sqrt ((r : ℝ) / D) *
      |∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) * beta c Y u (r * e)|) ≤
      beta c Y u D * (Real.exp (PrimeEstimates.primeConstant * c +
        (PrimeEstimates.primeConstant / Y) * (largeLog Y D / (2 * Real.log Y)) * u) - 1) := by
  have hY1 : 1 < Y := by linarith
  have hbase := DivisorBound.multiplicative_divisor_bound (beta c Y u) (beta_one c Y u)
    (beta_mul c Y u) (fun p hp => beta_pos hp.ne_zero c Y u)
    (fun p hp => beta_le_one hc0 hY1 hu0 hp.ne_zero) hD
    (fun p hp => beta_prime_gap hc1 hY hlog hu1 (Nat.prime_of_mem_primeFactors hp))
  have hprod : (∏ p ∈ D.primeFactors,
      (1 + (1 - beta c Y u p) / (Real.sqrt p * beta c Y u p - 1))) ≤
      Real.exp (primeError c Y u D) := by
    have heq : primeError c Y u D =
        ∑ p ∈ D.primeFactors, (1 - beta c Y u p) / (Real.sqrt p * beta c Y u p - 1) := by
      unfold primeError
      apply sum_congr rfl
      intro p hp
      exact (prime_loss_eq c Y u (Nat.prime_of_mem_primeFactors hp)).symm
    rw [heq]
    apply CompleteSum.product_one_add_le_exp_sum
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact div_nonneg (sub_nonneg.mpr (beta_le_one hc0 hY1 hu0 hp'.ne_zero))
      (sub_pos.mpr (beta_prime_gap hc1 hY hlog hu1 hp')).le
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ (beta_pos hD.ne' c Y u).le
  exact sub_le_sub_right (hprod.trans (Real.exp_le_exp.mpr
    (primeError_le hc0 hc1 hY hlog hu0 hu1 D))) 1

theorem continuous_mobius_inner (c Y : ℝ) (r h : ℕ) :
    Continuous (fun u => ∑ e ∈ h.divisors,
      (ArithmeticFunction.moebius e : ℝ) * beta c Y u (r * e)) := by
  apply continuous_finset_sum
  intro e he
  exact continuous_const.mul (continuous_beta c Y (r * e))

/-- Finite Möbius sums commute with the defining Beta average. -/
theorem average_mobius_inner (c Y : ℝ) (hk : 0 < c * Y) (r h : ℕ) :
    Weights.average (c * Y) (fun u => ∑ e ∈ h.divisors,
      (ArithmeticFunction.moebius e : ℝ) * beta c Y u (r * e)) =
      ∑ e ∈ h.divisors, (ArithmeticFunction.moebius e : ℝ) * averagedWeight c Y (r * e) := by
  rw [Weights.average_finset_sum h.divisors hk
    (fun e u => (ArithmeticFunction.moebius e : ℝ) * beta c Y u (r * e))
    (fun e _ => continuous_const.mul (continuous_beta c Y (r * e)))]
  apply sum_congr rfl
  intro e he
  exact Weights.average_const_mul (c * Y) (ArithmeticFunction.moebius e)
    (fun u => beta c Y u (r * e))

/-- The paper's averaged divisor estimate, now for the actual arithmetic
weights and with an explicit absolute constant and explicit parameter bounds. -/
theorem averagedWeight_divisor_bound {c Y : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (hY : 2 ≤ Y) (hlog : 2 ≤ Real.log Y)
    (hYlarge : 2 * PrimeEstimates.primeConstant ≤ Y)
    (hcsmall : 3 * PrimeEstimates.primeConstant * c ≤ 1)
    {D : ℕ} (hD : 0 < D) :
    (∑ r ∈ D.divisors.filter (fun r => r < D), Real.sqrt ((r : ℝ) / D) *
      |∑ e ∈ (D / r).divisors,
        (ArithmeticFunction.moebius e : ℝ) * averagedWeight c Y (r * e)|) ≤
      (6 * PrimeEstimates.primeConstant * c) * averagedWeight c Y D := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hk : 0 < c * Y := mul_pos hc0 hY0
  have hC0 := PrimeEstimates.primeConstant_pos
  have heps0 : 0 ≤ PrimeEstimates.primeConstant / Y := div_nonneg hC0.le hY0.le
  have heps1 : PrimeEstimates.primeConstant / Y ≤ 1 / 2 := by
    apply (div_le_iff₀ hY0).mpr
    linarith
  have heq : PrimeEstimates.primeConstant * c +
      2 * (c * Y) * (PrimeEstimates.primeConstant / Y) =
      3 * PrimeEstimates.primeConstant * c := by
    field_simp
    ring
  have hsmall : PrimeEstimates.primeConstant * c +
      2 * (c * Y) * (PrimeEstimates.primeConstant / Y) ≤ 1 := by
    rw [heq]
    exact hcsmall
  have hbound := Weights.sum_abs_average_le_linear
    (s := D.divisors.filter (fun r => r < D))
    (k := c * Y) (A := (c / Y) * smallLog Y D)
    (B := largeLog Y D / (2 * Real.log Y))
    (K := PrimeEstimates.primeConstant * c) (ε := PrimeEstimates.primeConstant / Y)
    hk (mul_nonneg hC0.le hc0.le) heps0 heps1 hsmall
    (fun r => Real.sqrt ((r : ℝ) / D)) (fun r _ => Real.sqrt_nonneg _)
    (fun r u => ∑ e ∈ (D / r).divisors,
      (ArithmeticFunction.moebius e : ℝ) * beta c Y u (r * e))
    (fun r _ => continuous_mobius_inner c Y r (D / r))
    (E := fun u => PrimeEstimates.primeConstant * c +
      (PrimeEstimates.primeConstant / Y) * (largeLog Y D / (2 * Real.log Y)) * u)
    (by fun_prop)
    (by
      intro u hu
      simpa only [beta_apply hD.ne'] using
        beta_divisor_bound hc0.le hc1 hY hlog hu.1 hu.2 hD)
    (fun u hu => le_rfl)
  simp only [average_mobius_inner c Y hk] at hbound
  rw [← averagedWeight_eq c Y hD.ne', heq] at hbound
  convert hbound using 1
  ring

end Squares.ArithmeticWeights
