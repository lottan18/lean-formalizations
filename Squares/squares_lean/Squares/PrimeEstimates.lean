import Squares.Weights
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Module

/-!
# Prime sums needed by the averaged weights

The bounds in this file have explicit constants.  In particular the weighted
Chebyshev estimate is deduced from Mathlib's elementary primorial bound.
-/

open Finset
open scoped BigOperators

namespace Squares.PrimeEstimates

noncomputable def primeLog (p : ℕ) : ℝ := if p.Prime then Real.log p else 0

noncomputable def theta (n : ℕ) : ℝ := ∑ p ∈ range (n + 1), primeLog p

theorem primeLog_nonneg (p : ℕ) : 0 ≤ primeLog p := by
  unfold primeLog
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

@[simp] theorem primeLog_zero : primeLog 0 = 0 := by simp [primeLog]

theorem theta_eq_log_primorial (n : ℕ) : theta n = Real.log (primorial n) := by
  rw [primorial, Nat.cast_prod, Real.log_prod]
  · simp [theta, primeLog, Finset.sum_filter]
  · intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

theorem theta_le (n : ℕ) : theta n ≤ (n : ℝ) * Real.log 4 := by
  rw [theta_eq_log_primorial]
  calc
    Real.log (primorial n) ≤ Real.log ((4 : ℝ) ^ n) := by
      apply Real.log_le_log
      · exact_mod_cast primorial_pos n
      · exact_mod_cast primorial_le_4_pow n
    _ = (n : ℝ) * Real.log 4 := Real.log_pow _ _

theorem primeLog_shift_sum (n : ℕ) :
    (∑ i ∈ range n, primeLog (i + 1)) = theta n := by
  unfold theta
  rw [Finset.sum_range_succ']
  simp

/-- Discrete summation by parts transfers a bound on all partial sums
to a bound with any nonnegative decreasing weight. -/
theorem sum_mul_le_of_prefix_le (a b f : ℕ → ℝ) (n : ℕ)
    (hf0 : ∀ i, 0 ≤ f i) (hf : Antitone f)
    (hab : ∀ m ≤ n, ∑ i ∈ range m, a i ≤ ∑ i ∈ range m, b i) :
    ∑ i ∈ range n, f i * a i ≤ ∑ i ∈ range n, f i * b i := by
  have ha := Finset.sum_range_by_parts f a n
  have hb := Finset.sum_range_by_parts f b n
  simp only [smul_eq_mul] at ha hb
  rw [ha, hb]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (hab n le_rfl) (hf0 _)
  · apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonpos_left (hab (i + 1) (by
      have := Finset.mem_range.mp hi
      omega))
    exact sub_nonpos.mpr (hf (Nat.le_succ i))

theorem inv_sqrt_succ_le (n : ℕ) :
    1 / Real.sqrt (n + 1 : ℝ) ≤ 2 * (Real.sqrt (n + 1 : ℝ) - Real.sqrt n) := by
  have hy : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hy2 := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hx2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [div_le_iff₀ hy]
  nlinarith [sq_nonneg (Real.sqrt (n + 1 : ℝ) - Real.sqrt n)]

theorem sum_inv_sqrt_succ_le (n : ℕ) :
    (∑ i ∈ range n, 1 / Real.sqrt (i + 1 : ℝ)) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := inv_sqrt_succ_le n
      push_cast
      linarith

theorem antitone_inv_sqrt_succ : Antitone (fun n : ℕ => 1 / Real.sqrt (n + 1 : ℝ)) := by
  intro i j hij
  apply one_div_le_one_div_of_le
  · exact Real.sqrt_pos.2 (by positivity)
  · apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.add_le_add_right hij 1

/-- A weighted Chebyshev estimate with the absolute constant `2*log 4`. -/
theorem sum_prime_log_div_sqrt_le (n : ℕ) :
    (∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / Real.sqrt p) ≤
      2 * Real.log 4 * Real.sqrt n := by
  have hpref : ∀ m ≤ n,
      ∑ i ∈ range m, primeLog (i + 1) ≤ ∑ i ∈ range m, Real.log 4 := by
    intro m hm
    simpa [primeLog_shift_sum] using theta_le m
  have h := sum_mul_le_of_prefix_le (fun i => primeLog (i + 1)) (fun _ => Real.log 4)
    (fun i => 1 / Real.sqrt (i + 1 : ℝ)) n (by intro i; positivity)
    antitone_inv_sqrt_succ hpref
  have hleft : (∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / Real.sqrt p) =
      ∑ i ∈ range n, (1 / Real.sqrt (i + 1 : ℝ)) * primeLog (i + 1) := by
    rw [Finset.sum_filter, Finset.sum_range_succ']
    simp only [Nat.not_prime_zero, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    unfold primeLog
    split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  rw [hleft]
  calc
    (∑ i ∈ range n, (1 / Real.sqrt (i + 1 : ℝ)) * primeLog (i + 1))
        ≤ ∑ i ∈ range n, (1 / Real.sqrt (i + 1 : ℝ)) * Real.log 4 := h
    _ = Real.log 4 * (∑ i ∈ range n, 1 / Real.sqrt (i + 1 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ Real.log 4 * (2 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le n) (Real.log_nonneg (by norm_num))
    _ = 2 * Real.log 4 * Real.sqrt n := by ring

theorem sum_prime_log_div_sqrt_le_of_le (s : Finset ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (hprime : ∀ p ∈ s, p.Prime) (hbound : ∀ p ∈ s, (p : ℝ) ≤ Y ^ 2) :
    (∑ p ∈ s, Real.log p / Real.sqrt p) ≤ 2 * Real.log 4 * Y := by
  have hsub : s ⊆ (range (⌊Y ^ 2⌋₊ + 1)).filter Nat.Prime := by
    intro p hp
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hbound p hp))), hprime p hp⟩
  calc
    (∑ p ∈ s, Real.log p / Real.sqrt p)
        ≤ ∑ p ∈ (range (⌊Y ^ 2⌋₊ + 1)).filter Nat.Prime, Real.log p / Real.sqrt p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp hps
          exact div_nonneg (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ 2 * Real.log 4 * Real.sqrt (⌊Y ^ 2⌋₊ : ℝ) := sum_prime_log_div_sqrt_le _
    _ ≤ 2 * Real.log 4 * Y := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.sqrt_le_iff.mpr ⟨hY, Nat.floor_le (sq_nonneg Y)⟩

theorem sum_log_prime_divisors_le (s : Finset ℕ) {D : ℕ} (hD : 0 < D)
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ D) :
    (∑ p ∈ s, Real.log p) ≤ Real.log D := by
  have hp : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hd : (∏ p ∈ s, p) ∣ D := Finset.prod_primes_dvd D
    (fun p hp => (hprime p hp).prime) hdvd
  rw [← Real.log_prod s (fun p => (p : ℝ)) (fun p hp => by
    dsimp only
    exact_mod_cast (hprime p hp).ne_zero), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast Nat.le_of_dvd hD hd)

/-- A fixed positive lower proportion of a prime-power denominator. -/
noncomputable def denominatorGap : ℝ := 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))

theorem denominatorGap_pos : 0 < denominatorGap := by
  unfold denominatorGap
  have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (by norm_num : -(1 / 4 : ℝ) < 0)
  linarith

noncomputable def localConstant : ℝ := denominatorGap⁻¹

theorem localConstant_pos : 0 < localConstant := inv_pos.mpr denominatorGap_pos

/-- The error term from one prime in the multiplicative divisor bound. -/
noncomputable def localLoss (p a : ℝ) : ℝ :=
  (1 - p ^ (-a)) / (p ^ ((1 / 2 : ℝ) - a) - 1)

theorem localLoss_eq (p a : ℝ) (hp : 0 < p) :
    localLoss p a = (1 - p ^ (-a)) / (Real.sqrt p * p ^ (-a) - 1) := by
  unfold localLoss
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]
  congr 3

theorem prime_denominator_lower {p a : ℝ} (hp : 2 ≤ p) (ha : a ≤ 1 / 4) :
    denominatorGap * p ^ ((1 / 2 : ℝ) - a) ≤ p ^ ((1 / 2 : ℝ) - a) - 1 := by
  have hp0 : 0 < p := by linarith
  have hpow : p ^ (-((1 / 2 : ℝ) - a)) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      p ^ (-((1 / 2 : ℝ) - a)) ≤ p ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)
  have h := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hp0 ((1 / 2 : ℝ) - a)).le
  rw [← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero] at h
  unfold denominatorGap
  nlinarith

theorem localLoss_le {p a : ℝ} (hp : 2 ≤ p) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) :
    localLoss p a ≤ localConstant * a * Real.log p * p ^ (a - (1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hpow0 := Real.rpow_pos_of_pos hp0 ((1 / 2 : ℝ) - a)
  have hsmall0 : 0 < denominatorGap * p ^ ((1 / 2 : ℝ) - a) :=
    mul_pos denominatorGap_pos hpow0
  have hden := prime_denominator_lower hp ha1
  have hden0 : 0 < p ^ ((1 / 2 : ℝ) - a) - 1 := hsmall0.trans_le hden
  have hnum : 1 - p ^ (-a) ≤ a * Real.log p := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log p * (-a))
    nlinarith
  have hx : 0 ≤ a * Real.log p := mul_nonneg ha0 (Real.log_nonneg (by linarith))
  unfold localLoss
  calc
    (1 - p ^ (-a)) / (p ^ ((1 / 2 : ℝ) - a) - 1)
        ≤ (a * Real.log p) / (p ^ ((1 / 2 : ℝ) - a) - 1) :=
          div_le_div_of_nonneg_right hnum hden0.le
    _ ≤ (a * Real.log p) / (denominatorGap * p ^ ((1 / 2 : ℝ) - a)) :=
      div_le_div_of_nonneg_left hx hsmall0 hden
    _ = localConstant * a * Real.log p * p ^ (a - (1 / 2 : ℝ)) := by
      rw [show a - (1 / 2 : ℝ) = -((1 / 2 : ℝ) - a) by ring, Real.rpow_neg hp0.le]
      unfold localConstant
      field_simp

theorem localLoss_eq_exp (p a : ℝ) (hp : 0 < p) :
    localLoss p a =
      (1 - Real.exp (-a * Real.log p)) / (Real.sqrt p * Real.exp (-a * Real.log p) - 1) := by
  rw [localLoss_eq p a hp, Real.rpow_def_of_pos hp, mul_comm (Real.log p) (-a)]

theorem sqrt_mul_rpow_gt_one {p a : ℝ} (hp : 2 ≤ p) (ha : a ≤ 1 / 4) :
    1 < Real.sqrt p * p ^ (-a) := by
  have hp0 : 0 < p := by linarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0]
  exact Real.one_lt_rpow (by linarith) (by linarith)

theorem small_prime_power_le_exp {p Y a : ℝ} (hp : 0 < p) (_hY : 0 < Y)
    (hbound : p ≤ Y ^ 2) (ha : 0 ≤ a) (hscale : 2 * a * Real.log Y ≤ 1) :
    p ^ a ≤ Real.exp 1 := by
  rw [Real.rpow_def_of_pos hp]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_log hp hbound
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have h := mul_le_mul_of_nonneg_right hlog ha
  nlinarith

theorem small_prime_loss_le {p Y a : ℝ} (hp : 2 ≤ p) (hY : 0 < Y)
    (hbound : p ≤ Y ^ 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4)
    (hscale : 2 * a * Real.log Y ≤ 1) :
    localLoss p a ≤ (localConstant * a * Real.exp 1) * (Real.log p / Real.sqrt p) := by
  have hp0 : 0 < p := by linarith
  have hpow := small_prime_power_le_exp hp0 hY hbound ha0 hscale
  have hcoef : 0 ≤ localConstant * a * Real.log p := by
    apply mul_nonneg (mul_nonneg localConstant_pos.le ha0)
    exact Real.log_nonneg (by linarith)
  calc
    localLoss p a ≤ localConstant * a * Real.log p * p ^ (a - (1 / 2 : ℝ)) :=
      localLoss_le hp ha0 ha1
    _ = localConstant * a * Real.log p * (p ^ a / Real.sqrt p) := by
      rw [Real.rpow_sub hp0, ← Real.sqrt_eq_rpow]
    _ ≤ localConstant * a * Real.log p * (Real.exp 1 / Real.sqrt p) := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      exact div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg p)
    _ = (localConstant * a * Real.exp 1) * (Real.log p / Real.sqrt p) := by ring

noncomputable def smallConstant : ℝ := 2 * localConstant * Real.exp 1 * Real.log 4
noncomputable def largeConstant : ℝ := localConstant * Real.exp 1

theorem smallConstant_pos : 0 < smallConstant := by
  unfold smallConstant
  exact mul_pos (mul_pos (mul_pos (by norm_num) localConstant_pos) (Real.exp_pos _))
    (Real.log_pos (by norm_num))

theorem largeConstant_pos : 0 < largeConstant := mul_pos localConstant_pos (Real.exp_pos _)

theorem small_prime_loss_sum_le_aux (s : Finset ℕ) {Y a : ℝ} (hY : 0 < Y)
    (hprime : ∀ p ∈ s, p.Prime) (hbound : ∀ p ∈ s, (p : ℝ) ≤ Y ^ 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) (hscale : 2 * a * Real.log Y ≤ 1) :
    (∑ p ∈ s, localLoss p a) ≤ smallConstant * a * Y := by
  calc
    (∑ p ∈ s, localLoss p a)
        ≤ ∑ p ∈ s, (localConstant * a * Real.exp 1) * (Real.log p / Real.sqrt p) := by
          apply Finset.sum_le_sum
          intro p hp
          exact small_prime_loss_le (by exact_mod_cast (hprime p hp).two_le)
            hY (hbound p hp) ha0 ha1 hscale
    _ = (localConstant * a * Real.exp 1) * (∑ p ∈ s, Real.log p / Real.sqrt p) :=
      (Finset.mul_sum ..).symm
    _ ≤ (localConstant * a * Real.exp 1) * (2 * Real.log 4 * Y) := by
      apply mul_le_mul_of_nonneg_left (sum_prime_log_div_sqrt_le_of_le s hY.le hprime hbound)
      exact mul_nonneg (mul_nonneg localConstant_pos.le ha0) (Real.exp_pos _).le
    _ = smallConstant * a * Y := by unfold smallConstant; ring

/-- The whole small-prime contribution is at most an absolute constant
times `c`, with elementary explicit restrictions on the parameters. -/
theorem small_prime_loss_sum_le (s : Finset ℕ) {Y c : ℝ} (hY : 2 ≤ Y)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hprime : ∀ p ∈ s, p.Prime) (hbound : ∀ p ∈ s, (p : ℝ) ≤ Y ^ 2) :
    (∑ p ∈ s, localLoss p (c / Y)) ≤ smallConstant * c := by
  have hY0 : 0 < Y := by linarith
  have ha0 : 0 ≤ c / Y := div_nonneg hc0 hY0.le
  have ha1 : c / Y ≤ 1 / 4 := (div_le_iff₀ hY0).mpr (by linarith)
  have hscale : 2 * (c / Y) * Real.log Y ≤ 1 := by
    have hlog : Real.log Y ≤ Y := (Real.log_le_sub_one_of_pos hY0).trans (by linarith)
    calc
      2 * (c / Y) * Real.log Y ≤ 2 * (c / Y) * Y :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * c := by field_simp
      _ ≤ 1 := by linarith
  have h := small_prime_loss_sum_le_aux s hY0 hprime hbound ha0 ha1 hscale
  convert h using 1; field_simp

theorem large_prime_power_le {p Y u : ℝ} (hY : 0 < Y) (hlog : 2 ≤ Real.log Y)
    (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hbound : Y ^ 2 ≤ p) :
    p ^ (u / (2 * Real.log Y) - (1 / 2 : ℝ)) ≤ Real.exp 1 / Y := by
  have hlog0 : 0 < Real.log Y := by linarith
  have hp0 : 0 < p := (sq_pos_of_pos hY).trans_le hbound
  have ha1 : u / (2 * Real.log Y) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hlogp := Real.log_le_log (sq_pos_of_pos hY) hbound
  rw [Real.log_pow] at hlogp
  norm_num at hlogp
  calc
    p ^ (u / (2 * Real.log Y) - (1 / 2 : ℝ)) =
        Real.exp (Real.log p * (u / (2 * Real.log Y) - (1 / 2 : ℝ))) :=
          Real.rpow_def_of_pos hp0 _
    _ ≤ Real.exp ((2 * Real.log Y) * (u / (2 * Real.log Y) - (1 / 2 : ℝ))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_right hlogp (by linarith)
    _ = Real.exp (u - Real.log Y) := by
      congr 1
      field_simp
      ring
    _ = Real.exp u / Y := by rw [Real.exp_sub, Real.exp_log hY]
    _ ≤ Real.exp 1 / Y := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hu1) hY.le

theorem large_prime_loss_le {p Y u : ℝ} (hp : 2 ≤ p) (hY : 0 < Y)
    (hlog : 2 ≤ Real.log Y) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hbound : Y ^ 2 ≤ p) :
    localLoss p (u / (2 * Real.log Y)) ≤
      (largeConstant * u / (2 * Y * Real.log Y)) * Real.log p := by
  have hlog0 : 0 < Real.log Y := by linarith
  have ha0 : 0 ≤ u / (2 * Real.log Y) := by positivity
  have ha1 : u / (2 * Real.log Y) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  calc
    localLoss p (u / (2 * Real.log Y)) ≤
        localConstant * (u / (2 * Real.log Y)) * Real.log p *
          p ^ (u / (2 * Real.log Y) - (1 / 2 : ℝ)) := localLoss_le hp ha0 ha1
    _ ≤ localConstant * (u / (2 * Real.log Y)) * Real.log p * (Real.exp 1 / Y) := by
      apply mul_le_mul_of_nonneg_left (large_prime_power_le hY hlog hu0 hu1 hbound)
      exact mul_nonneg (mul_nonneg localConstant_pos.le ha0) (Real.log_nonneg (by linarith))
    _ = (largeConstant * u / (2 * Y * Real.log Y)) * Real.log p := by
      unfold largeConstant
      ring

theorem large_prime_loss_sum_le (s : Finset ℕ) {Y u : ℝ} (hY : 0 < Y)
    (hlog : 2 ≤ Real.log Y) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hprime : ∀ p ∈ s, p.Prime) (hbound : ∀ p ∈ s, Y ^ 2 ≤ (p : ℝ)) :
    (∑ p ∈ s, localLoss p (u / (2 * Real.log Y))) ≤
      (largeConstant * u / (2 * Y * Real.log Y)) * ∑ p ∈ s, Real.log p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  exact large_prime_loss_le (by exact_mod_cast (hprime p hp).two_le)
    hY hlog hu0 hu1 (hbound p hp)

noncomputable def primeConstant : ℝ := smallConstant + largeConstant

theorem primeConstant_pos : 0 < primeConstant := add_pos smallConstant_pos largeConstant_pos

/-- The complete small/large-prime estimate, with one absolute constant. -/
theorem small_large_prime_loss_sum_le (s t : Finset ℕ) {Y c u : ℝ} (hY : 2 ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hsprime : ∀ p ∈ s, p.Prime) (hsbound : ∀ p ∈ s, (p : ℝ) ≤ Y ^ 2)
    (htprime : ∀ p ∈ t, p.Prime) (htbound : ∀ p ∈ t, Y ^ 2 ≤ (p : ℝ)) :
    (∑ p ∈ s, localLoss p (c / Y)) + (∑ p ∈ t, localLoss p (u / (2 * Real.log Y))) ≤
      primeConstant * (c + u * (∑ p ∈ t, Real.log p) / (2 * Y * Real.log Y)) := by
  have hY0 : 0 < Y := by linarith
  have hlog0 : 0 < Real.log Y := by linarith
  have hs := small_prime_loss_sum_le s hY hc0 hc1 hsprime hsbound
  have ht := large_prime_loss_sum_le t hY0 hlog hu0 hu1 htprime htbound
  have hsum0 : 0 ≤ ∑ p ∈ t, Real.log p := Finset.sum_nonneg (fun p hp => Real.log_natCast_nonneg _)
  have hR : 0 ≤ u * (∑ p ∈ t, Real.log p) / (2 * Y * Real.log Y) := by positivity
  have heq : (largeConstant * u / (2 * Y * Real.log Y)) * (∑ p ∈ t, Real.log p) =
      largeConstant * (u * (∑ p ∈ t, Real.log p) / (2 * Y * Real.log Y)) := by ring
  rw [heq] at ht
  unfold primeConstant
  nlinarith [mul_nonneg largeConstant_pos.le hc0, mul_nonneg smallConstant_pos.le hR]

/-- Version allowing the logarithms of distinct large primes to be replaced
by the logarithm of the rough part, or by its factorization-log definition. -/
theorem small_large_prime_loss_sum_le_of_sum_log_le (s t : Finset ℕ) {Y c u L : ℝ}
    (hY : 2 ≤ Y) (hlog : 2 ≤ Real.log Y) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hsprime : ∀ p ∈ s, p.Prime) (hsbound : ∀ p ∈ s, (p : ℝ) ≤ Y ^ 2)
    (htprime : ∀ p ∈ t, p.Prime) (htbound : ∀ p ∈ t, Y ^ 2 ≤ (p : ℝ))
    (hL : (∑ p ∈ t, Real.log p) ≤ L) :
    (∑ p ∈ s, localLoss p (c / Y)) + (∑ p ∈ t, localLoss p (u / (2 * Real.log Y))) ≤
      primeConstant * (c + u * L / (2 * Y * Real.log Y)) := by
  apply (small_large_prime_loss_sum_le s t hY hlog hc0 hc1 hu0 hu1
    hsprime hsbound htprime htbound).trans
  apply mul_le_mul_of_nonneg_left _ primeConstant_pos.le
  apply add_le_add_left
  apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hu0)
  have hY0 : 0 < Y := by linarith
  have hlog0 : 0 < Real.log Y := by linarith
  positivity

end Squares.PrimeEstimates
