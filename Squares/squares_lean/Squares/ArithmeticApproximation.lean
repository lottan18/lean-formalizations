import Squares.GaussReduction
import Squares.ArithmeticWeights
import Squares.Mobius
import Squares.TailProduct

/-!
# Approximation of the actual complete-sum average

The cutoff error is controlled by the already proved tail bound for `b_d`.
All quadratic sums below are the actual sums on `ZMod q`.
-/

open Finset
open scoped BigOperators

namespace Squares.ArithmeticApproximation

open Squares.GaussAlgebra

noncomputable def gaussMean (q a r : ℕ) [NeZero q] : ℂ :=
  quadraticSum ((a * r ^ 2 : ℕ) : ZMod q) / (q : ℂ)

noncomputable def completeAverage (q a V : ℕ) [NeZero q] (b : ℕ → ℝ) : ℂ :=
  ∑ v ∈ Icc 1 V, gaussMean q a v * (mobiusWeight V b v : ℂ)

noncomputable def innerSum (b : ℕ → ℝ) (D r : ℕ) : ℝ :=
  ∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) * b (r * e)

noncomputable def truncatedInnerSum (V : ℕ) (b : ℕ → ℝ) (D r : ℕ) : ℝ :=
  ∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) *
    (if r * e ≤ V then b (r * e) else 0)

noncomputable def completedAverage (q a : ℕ) [NeZero q] (b : ℕ → ℝ) : ℂ :=
  ∑ r ∈ (DivisorRoot.D q).divisors, gaussMean q a r * (innerSum b (DivisorRoot.D q) r : ℂ)

theorem gaussMean_at_D (q a : ℕ) [NeZero q] : gaussMean q a (DivisorRoot.D q) = 1 := by
  simpa only [gaussMean, Nat.cast_mul, Nat.cast_pow] using
    normalized_fully_divisible (a : ZMod q) (DivisorRoot.D q) (DivisorRoot.dvd_D_sq q)

theorem gaussMean_norm_le (q a r : ℕ) [NeZero q] (ha : a.Coprime q)
    (hr : r ∣ DivisorRoot.D q) :
    ‖gaussMean q a r‖ ≤ Real.sqrt 2 * Real.sqrt ((r : ℝ) / DivisorRoot.D q) := by
  have h := GaussReduction.divisor_normalized_norm_le a r ha hr
  rw [show 2 * (r : ℝ) / DivisorRoot.D q = 2 * ((r : ℝ) / DivisorRoot.D q) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h

/-- Exact regrouping of the actual finite dilation average. -/
theorem completeAverage_grouped (q a V : ℕ) [NeZero q] (b : ℕ → ℝ) :
    completeAverage q a V b =
      ∑ r ∈ (DivisorRoot.D q).divisors, gaussMean q a r *
        (truncatedInnerSum V b (DivisorRoot.D q) r : ℂ) := by
  have hD : 0 < DivisorRoot.D q := Nat.pos_of_ne_zero (DivisorRoot.D_ne_zero (NeZero.ne q))
  calc
    completeAverage q a V b = ∑ v ∈ Icc 1 V,
        mobiusWeight V b v • gaussMean q a (v.gcd (DivisorRoot.D q)) := by
      apply sum_congr rfl
      intro v hv
      have hv0 := (mem_Icc.mp hv).1
      rw [gaussMean, GaussReduction.quadraticSum_gcd_D a v (Nat.ne_of_gt hv0)]
      simp [gaussMean, Complex.real_smul, mul_comm]
    _ = _ := by
      rw [sum_gcd_grouped_mobiusWeight V b (DivisorRoot.D q) hD (fun r => gaussMean q a r)]
      simp only [truncatedInnerSum, Complex.real_smul, mul_comm]

/-- The scalar cutoff error, retaining the exact absolute Möbius divisor sum. -/
theorem truncatedInnerSum_error (V : ℕ) (b : ℕ → ℝ) (D r : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (htail : ∀ d, V < d → |b d| ≤ δ) :
    |truncatedInnerSum V b D r - innerSum b D r| ≤
      δ * ∑ e ∈ (D / r).divisors, |(ArithmeticFunction.moebius e : ℝ)| := by
  unfold truncatedInnerSum innerSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ (D / r).divisors,
      |(ArithmeticFunction.moebius e : ℝ) * (if r * e ≤ V then b (r * e) else 0) -
        (ArithmeticFunction.moebius e : ℝ) * b (r * e)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (D / r).divisors, |(ArithmeticFunction.moebius e : ℝ)| * δ := by
      apply sum_le_sum
      intro e he
      by_cases h : r * e ≤ V
      · simp only [if_pos h, sub_self, abs_zero]
        exact mul_nonneg (abs_nonneg _) hδ
      · simp only [if_neg h, mul_zero, zero_sub, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (htail (r * e) (lt_of_not_ge h)) (abs_nonneg _)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro e he; ring

/-- The unestimated completion error, before invoking square-root cancellation. -/
theorem completeAverage_completion_error (q a V : ℕ) [NeZero q] (b : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (htail : ∀ d, V < d → |b d| ≤ δ) :
    ‖completeAverage q a V b - completedAverage q a b‖ ≤
      δ * ∑ r ∈ (DivisorRoot.D q).divisors, ‖gaussMean q a r‖ *
        ∑ e ∈ (DivisorRoot.D q / r).divisors, |(ArithmeticFunction.moebius e : ℝ)| := by
  have heq : completeAverage q a V b - completedAverage q a b =
      ∑ r ∈ (DivisorRoot.D q).divisors, gaussMean q a r *
        ((truncatedInnerSum V b (DivisorRoot.D q) r - innerSum b (DivisorRoot.D q) r : ℝ) : ℂ) := by
    rw [completeAverage_grouped, completedAverage, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ ∑ r ∈ (DivisorRoot.D q).divisors, ‖gaussMean q a r *
        ((truncatedInnerSum V b (DivisorRoot.D q) r - innerSum b (DivisorRoot.D q) r : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ (DivisorRoot.D q).divisors, ‖gaussMean q a r‖ *
        (δ * ∑ e ∈ (DivisorRoot.D q / r).divisors, |(ArithmeticFunction.moebius e : ℝ)|) := by
      apply sum_le_sum
      intro r hr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (truncatedInnerSum_error V b _ r hδ htail) (norm_nonneg _)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro r hr; ring

/-- The elementary real square-root identity behind complementary divisors. -/
theorem sqrt_divisor_ratio {D r : ℕ} (hr : r ∈ D.divisors) :
    Real.sqrt ((r : ℝ) / D) = 1 / Real.sqrt (D / r : ℕ) := by
  obtain ⟨hrD, hD⟩ := Nat.mem_divisors.mp hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_mem_divisors hr
  have hD0 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hcast : (D / r : ℕ) = (D : ℝ) / r := by
    apply (eq_div_iff hr0.ne').mpr
    exact_mod_cast (Nat.div_mul_cancel hrD)
  rw [hcast, Real.sqrt_div hr0.le, Real.sqrt_div hD0.le]
  field_simp [(Real.sqrt_pos.mpr hr0).ne', (Real.sqrt_pos.mpr hD0).ne']

/-- Completion error with the exact finite arithmetic factor to be estimated
by an Euler product. -/
theorem completeAverage_completion_error_divisor (q a V : ℕ) [NeZero q]
    (ha : a.Coprime q) (b : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (htail : ∀ d, V < d → |b d| ≤ δ) :
    ‖completeAverage q a V b - completedAverage q a b‖ ≤
      δ * Real.sqrt 2 * ∑ h ∈ (DivisorRoot.D q).divisors,
        (1 / Real.sqrt h) * ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)| := by
  apply (completeAverage_completion_error q a V b hδ htail).trans
  calc
    δ * ∑ r ∈ (DivisorRoot.D q).divisors, ‖gaussMean q a r‖ *
        ∑ e ∈ (DivisorRoot.D q / r).divisors, |(ArithmeticFunction.moebius e : ℝ)|
      ≤ δ * ∑ r ∈ (DivisorRoot.D q).divisors,
        (Real.sqrt 2 * (1 / Real.sqrt (DivisorRoot.D q / r : ℕ))) *
          ∑ e ∈ (DivisorRoot.D q / r).divisors, |(ArithmeticFunction.moebius e : ℝ)| := by
        apply mul_le_mul_of_nonneg_left _ hδ
        apply sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => abs_nonneg _))
        rw [← sqrt_divisor_ratio hr]
        exact gaussMean_norm_le q a r ha (Nat.mem_divisors.mp hr).1
    _ = _ := by
      rw [show (∑ r ∈ (DivisorRoot.D q).divisors,
          (Real.sqrt 2 * (1 / Real.sqrt (DivisorRoot.D q / r : ℕ))) *
            ∑ e ∈ (DivisorRoot.D q / r).divisors, |(ArithmeticFunction.moebius e : ℝ)|) =
          Real.sqrt 2 * ∑ r ∈ (DivisorRoot.D q).divisors,
            (1 / Real.sqrt (DivisorRoot.D q / r : ℕ)) *
              ∑ e ∈ (DivisorRoot.D q / r).divisors, |(ArithmeticFunction.moebius e : ℝ)| by
        rw [mul_sum]
        apply sum_congr rfl
        intro r hr
        ring]
      rw [Nat.sum_div_divisors (DivisorRoot.D q)
        (fun h => (1 / Real.sqrt h) * ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)|)]
      ring

theorem innerSum_self (b : ℕ → ℝ) {D : ℕ} (hD : 0 < D) : innerSum b D D = b D := by
  simp [innerSum, Nat.div_self hD]

/-- The completed Gauss average differs from its distinguished term by the
proved relative arithmetic error. -/
theorem completedAverage_bound (q a : ℕ) [NeZero q] (ha : a.Coprime q)
    {c Y : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hY : 2 ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hYlarge : 2 * PrimeEstimates.primeConstant ≤ Y)
    (hcsmall : 3 * PrimeEstimates.primeConstant * c ≤ 1) :
    ‖completedAverage q a (ArithmeticWeights.averagedWeight c Y) -
      (ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) : ℂ)‖ ≤
      (6 * Real.sqrt 2 * PrimeEstimates.primeConstant * c) *
        ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) := by
  have hD : 0 < DivisorRoot.D q := Nat.pos_of_ne_zero (DivisorRoot.D_ne_zero (NeZero.ne q))
  have hscalar := ArithmeticWeights.averagedWeight_divisor_bound hc0 hc1 hY hlog hYlarge hcsmall hD
  rw [DivisorBound.proper_divisors_filter_eq_erase] at hscalar
  have h := CompleteSum.complete_sum_error (DivisorRoot.D q).divisors (DivisorRoot.D q)
    (Nat.mem_divisors_self _ hD.ne')
    (fun r => gaussMean q a r) (fun r => innerSum (ArithmeticWeights.averagedWeight c Y) (DivisorRoot.D q) r)
    (fun r => Real.sqrt ((r : ℝ) / DivisorRoot.D q))
    (ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q)) (Real.sqrt 2)
    (6 * PrimeEstimates.primeConstant * c) 0
    (completedAverage q a (ArithmeticWeights.averagedWeight c Y)) 0
    (gaussMean_at_D q a) (innerSum_self _ hD)
    (by simp [completedAverage]) (Real.sqrt_nonneg _)
    (fun r hr => gaussMean_norm_le q a r ha (Nat.mem_divisors.mp (mem_erase.mp hr).2).1)
    hscalar (by simp)
  simp only [add_zero] at h
  convert h using 1
  ring

/-- The actual C_q estimate, with the cutoff loss still displayed as a finite
arithmetic divisor sum. -/
theorem completeAverage_bound_divisor (q a V : ℕ) [NeZero q] (ha : a.Coprime q)
    {c Y δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hY : 2 ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hYlarge : 2 * PrimeEstimates.primeConstant ≤ Y)
    (hcsmall : 3 * PrimeEstimates.primeConstant * c ≤ 1) (hδ : 0 ≤ δ)
    (htail : ∀ d, V < d → |ArithmeticWeights.averagedWeight c Y d| ≤ δ) :
    ‖completeAverage q a V (ArithmeticWeights.averagedWeight c Y) -
      (ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) : ℂ)‖ ≤
      (6 * Real.sqrt 2 * PrimeEstimates.primeConstant * c) *
        ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) +
      δ * Real.sqrt 2 * ∑ h ∈ (DivisorRoot.D q).divisors,
        (1 / Real.sqrt h) * ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)| := by
  have htri : ‖completeAverage q a V (ArithmeticWeights.averagedWeight c Y) -
      (ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) : ℂ)‖ ≤
      ‖completeAverage q a V (ArithmeticWeights.averagedWeight c Y) -
        completedAverage q a (ArithmeticWeights.averagedWeight c Y)‖ +
      ‖completedAverage q a (ArithmeticWeights.averagedWeight c Y) -
        (ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) : ℂ)‖ := by
    simpa only [dist_eq_norm] using dist_triangle
      (completeAverage q a V (ArithmeticWeights.averagedWeight c Y))
      (completedAverage q a (ArithmeticWeights.averagedWeight c Y))
      (ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) : ℂ)
  apply htri.trans
  have ht := completeAverage_completion_error_divisor q a V ha
    (ArithmeticWeights.averagedWeight c Y) hδ htail
  have hm := completedAverage_bound q a ha hc0 hc1 hY hlog hYlarge hcsmall
  linarith

/-- Inserting the actual cutoff and the proved arithmetic-weight tail. -/
theorem completeAverage_bound_H (q a : ℕ) [NeZero q] (ha : a.Coprime q)
    {c Y H : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hY : 2 ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hYlarge : 2 * PrimeEstimates.primeConstant ≤ Y)
    (hcsmall : 3 * PrimeEstimates.primeConstant * c ≤ 1) (hH : 1 < H)
    (hrate : c / Y ≤ Y ^ (-(1 / 2 : ℝ)) / (2 * Real.log Y))
    (hbalance : Real.log H / (8 * Y) ≤ (Y / 2) * Real.log Y) :
    ‖completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊ (ArithmeticWeights.averagedWeight c Y) -
      (ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) : ℂ)‖ ≤
      (6 * Real.sqrt 2 * PrimeEstimates.primeConstant * c) *
        ArithmeticWeights.averagedWeight c Y (DivisorRoot.D q) +
      (2 * H ^ (-c / (8 * Y))) * Real.sqrt 2 * ∑ h ∈ (DivisorRoot.D q).divisors,
        (1 / Real.sqrt h) * ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)| := by
  have hY1 : 1 < Y := by linarith
  apply completeAverage_bound_divisor q a _ ha hc0 hc1 hY hlog hYlarge hcsmall
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_lt_one.trans hH).le _)
  · intro d hd
    have hd0 : d ≠ 0 := by omega
    rw [abs_of_nonneg (ArithmeticWeights.averagedWeight_bounds hc0 hY1 hd0).1.le]
    exact ArithmeticWeights.averagedWeight_tail hc0 hY1 hH hrate hbalance (Nat.lt_of_floor_lt hd)

/-- The closed completion tail, uniformly for `q ≤ H`. -/
theorem completeAverage_completion_error_H (q a : ℕ) [NeZero q] (ha : a.Coprime q)
    {c Y H : ℝ} (hc : 0 < c) (hY : 1 < Y) (hH : 1 < H) (hqH : (q : ℝ) ≤ H)
    (hrate : c / Y ≤ Y ^ (-(1 / 2 : ℝ)) / (2 * Real.log Y))
    (hbalance : Real.log H / (8 * Y) ≤ (Y / 2) * Real.log Y) :
    ‖completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊ (ArithmeticWeights.averagedWeight c Y) -
      completedAverage q a (ArithmeticWeights.averagedWeight c Y)‖ ≤
      2 * Real.sqrt 2 * H ^ (-c / (8 * Y)) *
        Real.exp (TailProduct.tailConstant * Real.sqrt (Real.log H)) := by
  have hδ : 0 ≤ 2 * H ^ (-c / (8 * Y)) := by positivity
  have ht := completeAverage_completion_error_divisor q a ⌊H ^ (1 / 8 : ℝ)⌋₊ ha
    (ArithmeticWeights.averagedWeight c Y) hδ
    (by
      intro d hd
      have hd0 : d ≠ 0 := by omega
      rw [abs_of_nonneg (ArithmeticWeights.averagedWeight_bounds hc hY hd0).1.le]
      exact ArithmeticWeights.averagedWeight_tail hc hY hH hrate hbalance (Nat.lt_of_floor_lt hd))
  have hD0 := DivisorRoot.D_ne_zero (NeZero.ne q)
  have hsum : (∑ h ∈ (DivisorRoot.D q).divisors, (1 / Real.sqrt h) *
      ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)|) ≤
      Real.exp (TailProduct.tailConstant * Real.sqrt (Real.log (DivisorRoot.D q))) := by
    by_cases hD1 : DivisorRoot.D q = 1
    · simp [hD1]
    · exact TailProduct.tail_sum_le_exp (by omega)
  have hDR : (0 : ℝ) < DivisorRoot.D q := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hDq : (DivisorRoot.D q : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (DivisorRoot.D_dvd q)
  have hexp : Real.exp (TailProduct.tailConstant * Real.sqrt (Real.log (DivisorRoot.D q))) ≤
      Real.exp (TailProduct.tailConstant * Real.sqrt (Real.log H)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ TailProduct.tailConstant_pos.le
    exact Real.sqrt_le_sqrt (Real.log_le_log hDR (hDq.trans hqH))
  apply ht.trans
  have h := mul_le_mul_of_nonneg_left (hsum.trans hexp)
    (mul_nonneg hδ (Real.sqrt_nonneg 2))
  convert h using 1
  ring

/-- Explicit absorption of the elementary tail product into a power saving. -/
theorem absorb_tail_factor {c Y H : ℝ} (hH : 1 < H)
    (habsorb : Real.log (2 * Real.sqrt 2) +
      TailProduct.tailConstant * Real.sqrt (Real.log H) ≤ (c / (16 * Y)) * Real.log H) :
    2 * Real.sqrt 2 * H ^ (-c / (8 * Y)) *
      Real.exp (TailProduct.tailConstant * Real.sqrt (Real.log H)) ≤ H ^ (-c / (16 * Y)) := by
  have hH0 : 0 < H := zero_lt_one.trans hH
  have htwo : 0 < 2 * Real.sqrt 2 := by positivity
  rw [Real.rpow_def_of_pos hH0, Real.rpow_def_of_pos hH0]
  calc
    _ = Real.exp (Real.log (2 * Real.sqrt 2) + Real.log H * (-c / (8 * Y)) +
        TailProduct.tailConstant * Real.sqrt (Real.log H)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log htwo]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      ring_nf at habsorb ⊢
      linarith only [habsorb]

/-- The completion error alone is already a fixed power saving in `H^(1/Y)`. -/
theorem completeAverage_completion_error_small (q a : ℕ) [NeZero q] (ha : a.Coprime q)
    {c Y H : ℝ} (hc : 0 < c) (hY : 1 < Y) (hH : 1 < H) (hqH : (q : ℝ) ≤ H)
    (hrate : c / Y ≤ Y ^ (-(1 / 2 : ℝ)) / (2 * Real.log Y))
    (hbalance : Real.log H / (8 * Y) ≤ (Y / 2) * Real.log Y)
    (habsorb : Real.log (2 * Real.sqrt 2) +
      TailProduct.tailConstant * Real.sqrt (Real.log H) ≤ (c / (16 * Y)) * Real.log H) :
    ‖completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊ (ArithmeticWeights.averagedWeight c Y) -
      completedAverage q a (ArithmeticWeights.averagedWeight c Y)‖ ≤ H ^ (-c / (16 * Y)) :=
  (completeAverage_completion_error_H q a ha hc hY hH hqH hrate hbalance).trans
    (absorb_tail_factor hH habsorb)

end Squares.ArithmeticApproximation
