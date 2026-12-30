import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Algebraic components of the lower-bound appendix

This file checks finite algebra and inequalities used by the manuscript's lower-bound
argument. It does **not** assert the full lower-bound theorem. In particular, it does
not construct the measures, evaluate quadratic Gauss sums, prove Harnack's inequality,
or establish the needed prime-distribution estimate. Hypotheses supplied by those
analytic and number-theoretic arguments are explicit parameters below.
-/

open scoped BigOperators

namespace Squares.LowerBound

/-- The dyadic masses preceding valuation `k` sum to `1 - 2⁻ᵏ`. -/
theorem dyadic_partial_sum (k : ℕ) :
    (∑ j ∈ Finset.range k, (1 / 2 : ℂ) ^ (j + 1)) = 1 - (1 / 2 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k hk =>
      rw [Finset.sum_range_succ, hk, pow_succ]
      ring

/-- The algebra of the valuation-stratified local mixture, once its Fourier
coefficients `1`, `τ`, and `0` have been established. -/
theorem local_mixture_moment (k : ℕ) (s t : ℝ) (hs : s ≠ 0) :
    (∑ j ∈ Finset.range k, (1 / 2 : ℂ) ^ (j + 1)) +
        (1 / 2 : ℂ) ^ (k + 1) * (-2 * Complex.I * (t : ℂ) / (s : ℂ)) =
      1 - (1 / 2 : ℂ) ^ k * (((s : ℂ) + (t : ℂ) * Complex.I) / (s : ℂ)) := by
  rw [dyadic_partial_sum, pow_succ]
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp [hsc]
  ring

/-- The exponent obtained by Poissonizing the local moment. This is the
algebraic identity only; the measure and interchange of sum and integral are
not assumptions hidden in this statement. -/
theorem poisson_exponent (d w s : ℂ) (hs : s ≠ 0) :
    Complex.exp (-s + s * (1 - d * w / s)) = Complex.exp (-d * w) := by
  congr 1
  field_simp [hs]
  ring

/-- Convergence and exact sum of the Poisson Fourier series. This is a
`HasSum` statement, not a formal manipulation of an unspecified series. -/
theorem poisson_fourier_series_hasSum (s z : ℂ) :
    HasSum (fun r : ℕ => Complex.exp (-s) * s ^ r / (Nat.factorial r : ℂ) * z ^ r)
      (Complex.exp (-s + s * z)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℂ (s * z)).mul_left
    (Complex.exp (-s))
  rw [← Complex.exp_eq_exp_ℂ] at h
  have hterm : (fun r : ℕ => Complex.exp (-s) * ((s * z) ^ r / (Nat.factorial r : ℂ))) =
      (fun r : ℕ => Complex.exp (-s) * s ^ r / (Nat.factorial r : ℂ) * z ^ r) := by
    funext r
    rw [mul_pow]
    ring
  rw [hterm, ← Complex.exp_add] at h
  exact h

/-- Poissonization of the local Fourier moment, with convergence included. -/
theorem poisson_local_series_hasSum (d w s : ℂ) (hs : s ≠ 0) :
    HasSum (fun r : ℕ => Complex.exp (-s) * s ^ r / (Nat.factorial r : ℂ) *
      (1 - d * w / s) ^ r) (Complex.exp (-d * w)) := by
  have h := poisson_fourier_series_hasSum s (1 - d * w / s)
  rw [poisson_exponent d w s hs] at h
  exact h

/-- The real Poisson masses sum to one. -/
theorem poisson_weights_hasSum (s : ℝ) :
    HasSum (fun r : ℕ => Real.exp (-s) * s ^ r / (Nat.factorial r : ℝ)) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ s).mul_left (Real.exp (-s))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h

/-- For a nonnegative rate these normalized masses are nonnegative. -/
theorem poisson_weight_nonneg (s : ℝ) (hs : 0 ≤ s) (r : ℕ) :
    0 ≤ Real.exp (-s) * s ^ r / (Nat.factorial r : ℝ) := by
  positivity

/-- The no-jump mass in the same distribution is exactly `exp(-s)`. -/
theorem poisson_zero_step_weight (s : ℝ) :
    Real.exp (-s) * s ^ (0 : ℕ) / (Nat.factorial 0 : ℝ) = Real.exp (-s) := by
  simp

/-- Abstract positivity of the local weights. Set `r = √p` and
`b = Im τ` to recover the manuscript's weights. -/
theorem local_weight_nonneg (r b χ : ℝ) (hr : 0 < r)
    (hb : |b| ≤ 1 / r) (hχ : |χ| ≤ 1) :
    0 ≤ 1 / (r * r) + b / r * χ := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hprod : |b * χ| ≤ 1 / r := by
    rw [abs_mul]
    calc
      |b| * |χ| ≤ |b| * 1 := mul_le_mul_of_nonneg_left hχ (abs_nonneg b)
      _ ≤ 1 / r := by simpa using hb
  have hlo : -(1 / r) ≤ b * χ := (abs_le.mp hprod).1
  have hid : 1 / (r * r) + b / r * χ = ((1 / r) + b * χ) / r := by
    field_simp [hr0]
  rw [hid]
  exact div_nonneg (by linarith) (le_of_lt hr)

/-- Positivity in the exact square-root parametrization used in the text. -/
theorem local_weight_sqrt_nonneg (p b χ : ℝ) (hp : 0 < p)
    (hb : |b| ≤ 1 / Real.sqrt p) (hχ : |χ| ≤ 1) :
    0 ≤ 1 / p + b / Real.sqrt p * χ := by
  have h := local_weight_nonneg (Real.sqrt p) b χ (Real.sqrt_pos.mpr hp) hb hχ
  simpa only [Real.mul_self_sqrt (le_of_lt hp)] using h

/-- Normalization of the finite local weights, conditional on character sum
zero and the cardinality identity. -/
theorem local_weights_sum_one {ι : Type*} (S : Finset ι) (p b : ℝ)
    (χ : ι → ℝ) (hp : p ≠ 0) (hcard : (S.card : ℝ) = p)
    (hχ : ∑ a ∈ S, χ a = 0) :
    (∑ a ∈ S, (1 / p + b * χ a)) = 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, hχ, mul_zero, add_zero, hcard]
  exact mul_one_div_cancel hp

/-- The contribution of one atom to a finite nonnegative average. No
normalization assumption is needed for this elementary inequality. -/
theorem finite_atom_bound {ι : Type*} (S : Finset ι) (weight P : ι → ℝ)
    (zeroPoint : ι) (hz : zeroPoint ∈ S)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hP : ∀ i ∈ S, 0 ≤ P i)
    (hPz : P zeroPoint = 1) :
    weight zeroPoint ≤ ∑ i ∈ S, weight i * P i := by
  have h := Finset.single_le_sum (fun i hi => mul_nonneg (hw i hi) (hP i hi)) hz
  simpa only [hPz, mul_one] using h

/-- Multiplication of the individual zero-step atom estimates. The
convolution atom inequality is a separate measure-theoretic input. -/
theorem product_atom_bound {ι : Type*} (S : Finset ι) (atom : ι → ℝ) (s : ℝ)
    (hatom : ∀ i ∈ S, Real.exp (-s) ≤ atom i) :
    Real.exp (-(S.card : ℝ) * s) ≤ ∏ i ∈ S, atom i := by
  calc
    Real.exp (-(S.card : ℝ) * s) = ∏ i ∈ S, Real.exp (-s) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ ∏ i ∈ S, atom i := Finset.prod_le_prod
      (fun _ _ => le_of_lt (Real.exp_pos _)) hatom

/-- A finite weighted-average argument: at least one valuation is at most
the proposed upper bound. -/
theorem exists_le_of_weighted_sum_le {ι : Type*} (S : Finset ι)
    (v w : ι → ℝ) (B : ℝ) (hne : S.Nonempty)
    (hw : ∀ i ∈ S, 0 < w i)
    (hbound : (∑ i ∈ S, v i * w i) ≤ B * ∑ i ∈ S, w i) :
    ∃ i ∈ S, v i ≤ B := by
  by_contra h
  push_neg at h
  have hlt : (∑ i ∈ S, B * w i) < ∑ i ∈ S, v i * w i := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro i hi
    exact mul_lt_mul_of_pos_right (h i hi) (hw i hi)
  rw [Finset.mul_sum] at hbound
  exact (not_lt_of_ge hbound) hlt

/-- Conditional lower bound for the sum of dyadic valuation factors. The
prime factorization and prime-distribution estimates must supply `hbound`. -/
theorem dyadic_rate_lower_bound {ι : Type*} (S : Finset ι)
    (v : ι → ℕ) (w : ι → ℝ) (B : ℝ) (hne : S.Nonempty)
    (hw : ∀ i ∈ S, 0 < w i)
    (hbound : (∑ i ∈ S, (v i : ℝ) * w i) ≤ B * ∑ i ∈ S, w i) :
    (1 / 2 : ℝ) ^ B ≤ ∑ i ∈ S, (1 / 2 : ℝ) ^ v i := by
  obtain ⟨i, hi, hvi⟩ := exists_le_of_weighted_sum_le S (fun i => (v i : ℝ))
    w B hne hw hbound
  calc
    (1 / 2 : ℝ) ^ B ≤ (1 / 2 : ℝ) ^ (v i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hvi
    _ = (1 / 2 : ℝ) ^ v i := Real.rpow_natCast _ _
    _ ≤ ∑ i ∈ S, (1 / 2 : ℝ) ^ v i :=
      Finset.single_le_sum (f := fun j => (1 / 2 : ℝ) ^ v j)
        (fun j _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (v j)) hi

/-- The same rate bound from separate factorization-budget and prime-mass
inputs, matching the two inequalities in the manuscript. -/
theorem dyadic_rate_lower_bound_of_budget {ι : Type*} (S : Finset ι)
    (v : ι → ℕ) (w : ι → ℝ) (B L : ℝ) (hB : 0 < B)
    (hne : S.Nonempty) (hw : ∀ i ∈ S, 0 < w i)
    (hbudget : (∑ i ∈ S, (v i : ℝ) * w i) ≤ L)
    (hmass : L / B ≤ ∑ i ∈ S, w i) :
    (1 / 2 : ℝ) ^ B ≤ ∑ i ∈ S, (1 / 2 : ℝ) ^ v i := by
  apply dyadic_rate_lower_bound S v w B hne hw
  have h := (div_le_iff₀ hB).mp hmass
  nlinarith

/-- The numerical comparison `2 ^ (-log L) ≥ 1/L` used in the appendix. -/
theorem dyadic_log_bound (L : ℝ) (hL : 1 ≤ L) :
    1 / L ≤ (1 / 2 : ℝ) ^ Real.log L := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  rw [Real.rpow_def_of_pos (by norm_num), hloghalf]
  have hexp : Real.exp (-Real.log L) ≤ Real.exp (-Real.log 2 * Real.log L) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog2) hlogL]
  simpa only [Real.exp_neg, Real.exp_log hLpos, one_div] using hexp

/-- The exact inverse-logarithm rate bound, with the prime-distribution
and valuation-budget inputs left as an explicit weighted-sum hypothesis. -/
theorem inverse_log_rate_bound {ι : Type*} (S : Finset ι)
    (v : ι → ℕ) (w : ι → ℝ) (X : ℝ) (hX : 1 ≤ Real.log X)
    (hne : S.Nonempty) (hw : ∀ i ∈ S, 0 < w i)
    (hbound : (∑ i ∈ S, (v i : ℝ) * w i) ≤
      Real.log (Real.log X) * ∑ i ∈ S, w i) :
    1 / Real.log X ≤ ∑ i ∈ S, (1 / 2 : ℝ) ^ v i := by
  exact (dyadic_log_bound (Real.log X) hX).trans
    (dyadic_rate_lower_bound S v w (Real.log (Real.log X)) hne hw hbound)

/-- The finite exponential polynomial used on the positive real axis. -/
noncomputable def average {ι : Type*} (S : Finset ι) (a M : ι → ℝ) (a₀ s : ℝ) : ℝ :=
  a₀ + ∑ n ∈ S, a n * Real.exp (-M n * s)

/-- The late-time error estimate, conditional on the coefficient and rate
bounds. All signs and cardinality factors are checked. -/
theorem average_tail_bound {ι : Type*} (S : Finset ι) (a M : ι → ℝ)
    (a₀ m s : ℝ) (ha₀ : 0 ≤ a₀) (hs : 0 ≤ s)
    (ha : ∀ n ∈ S, |a n| ≤ 2 * a₀) (hM : ∀ n ∈ S, m ≤ M n) :
    |average S a M a₀ s - a₀| ≤
      2 * a₀ * (S.card : ℝ) * Real.exp (-m * s) := by
  simp only [average, add_sub_cancel_left]
  calc
    |∑ n ∈ S, a n * Real.exp (-M n * s)|
        ≤ ∑ n ∈ S, |a n * Real.exp (-M n * s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, 2 * a₀ * Real.exp (-m * s) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (ha n hn)
      · apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr (hM n hn)) hs]
      · exact le_of_lt (Real.exp_pos _)
      · positivity
    _ = 2 * a₀ * (S.card : ℝ) * Real.exp (-m * s) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- A small tail makes the late-time average at most twice its constant
coefficient. -/
theorem average_le_two_constant_of_small_tail {ι : Type*}
    (S : Finset ι) (a M : ι → ℝ) (a₀ m s : ℝ)
    (ha₀ : 0 ≤ a₀) (hs : 0 ≤ s)
    (ha : ∀ n ∈ S, |a n| ≤ 2 * a₀) (hM : ∀ n ∈ S, m ≤ M n)
    (htail : 2 * (S.card : ℝ) * Real.exp (-m * s) ≤ 1) :
    average S a M a₀ s ≤ 2 * a₀ := by
  have h := average_tail_bound S a M a₀ m s ha₀ hs ha hM
  have hsmall := mul_le_mul_of_nonneg_left htail ha₀
  have hupper := (abs_le.mp h).2
  nlinarith

/-- The manuscript's explicit choice `s₁ = 2(log X)²` makes the scalar
tail factor at most one. -/
theorem scalar_tail_at_log_square (X : ℝ) (hX : 2 ≤ X) :
    2 * X * Real.exp (-(1 / Real.log X) * (2 * (Real.log X) ^ 2)) ≤ 1 := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogne : Real.log X ≠ 0 := ne_of_gt hlogpos
  have heq : -(1 / Real.log X) * (2 * (Real.log X) ^ 2) =
      -(Real.log X + Real.log X) := by
    field_simp [hlogne]
    ring
  simp only [heq, Real.exp_neg, Real.exp_add, Real.exp_log hXpos]
  have hid : 2 * X * (X * X)⁻¹ = 2 / X := by
    field_simp [ne_of_gt hXpos]
    ring
  rw [hid]
  exact (div_le_iff₀ hXpos).mpr (by simpa using hX)

/-- The late-time upper bound with the manuscript's actual parameters. -/
theorem average_at_log_square {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ X : ℝ) (ha₀ : 0 ≤ a₀) (hX : 2 ≤ X)
    (hcard : (S.card : ℝ) ≤ X)
    (ha : ∀ n ∈ S, |a n| ≤ 2 * a₀)
    (hM : ∀ n ∈ S, 1 / Real.log X ≤ M n) :
    average S a M a₀ (2 * (Real.log X) ^ 2) ≤ 2 * a₀ := by
  apply average_le_two_constant_of_small_tail S a M a₀ (1 / Real.log X)
    (2 * (Real.log X) ^ 2) ha₀ (by positivity) ha hM
  calc
    2 * (S.card : ℝ) * Real.exp (-(1 / Real.log X) * (2 * (Real.log X) ^ 2))
        ≤ 2 * X * Real.exp (-(1 / Real.log X) * (2 * (Real.log X) ^ 2)) := by
      gcongr
    _ ≤ 1 := scalar_tail_at_log_square X hX

/-- Conditional Harnack transfer. The Harnack inequality, the atom lower
bound, and the late-time bound are all explicit hypotheses. -/
theorem conditional_harnack_transfer (a₀ F₀ F₁ s₀ s₁ κ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hearly : Real.exp (-1) ≤ F₀)
    (hharnack : (s₀ / s₁) ^ κ * F₀ ≤ F₁)
    (hlate : F₁ ≤ 2 * a₀) :
    Real.exp (-1) / 2 * (s₀ / s₁) ^ κ ≤ a₀ := by
  have hp : 0 ≤ (s₀ / s₁) ^ κ :=
    Real.rpow_nonneg (le_of_lt (div_pos hs₀ hs₁)) κ
  have hm := mul_le_mul_of_nonneg_left hearly hp
  nlinarith

/-- The exact exponential form of the final Harnack loss when `s₀=1/K`.
This is still conditional on Harnack and the two comparison bounds. -/
theorem conditional_harnack_transfer_exponential (a₀ F₀ F₁ K s₁ κ : ℝ)
    (hK : 0 < K) (hs₁ : 0 < s₁)
    (hearly : Real.exp (-1) ≤ F₀)
    (hharnack : ((1 / K) / s₁) ^ κ * F₀ ≤ F₁)
    (hlate : F₁ ≤ 2 * a₀) :
    Real.exp (-1 - κ * Real.log (K * s₁)) / 2 ≤ a₀ := by
  have h := conditional_harnack_transfer a₀ F₀ F₁ (1 / K) s₁ κ
    (one_div_pos.mpr hK) hs₁ hearly hharnack hlate
  have hid : (1 / K) / s₁ = (K * s₁)⁻¹ := by
    field_simp [ne_of_gt hK, ne_of_gt hs₁]
  rw [hid, Real.rpow_def_of_pos (inv_pos.mpr (mul_pos hK hs₁)), Real.log_inv] at h
  have hexp : Real.exp (-1 - κ * Real.log (K * s₁)) =
      Real.exp (-1) * Real.exp (-Real.log (K * s₁) * κ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith

/-- The full finite lower-bound reduction with explicit missing analytic
inputs. `hearly` must come from the atom of the constructed measure and
`hharnack` must come from nonnegative harmonicity on the sector. This is
not the unconditional lower-bound theorem of the manuscript. -/
theorem conditional_lower_bound_from_average_comparison {ι : Type*}
    (S : Finset ι) (a M : ι → ℝ) (a₀ X K κ : ℝ)
    (ha₀ : 0 ≤ a₀) (hX : 2 ≤ X) (hK : 0 < K)
    (hcard : (S.card : ℝ) ≤ X)
    (ha : ∀ n ∈ S, |a n| ≤ 2 * a₀)
    (hM : ∀ n ∈ S, 1 / Real.log X ≤ M n)
    (hearly : Real.exp (-1) ≤ average S a M a₀ (1 / K))
    (hharnack : ((1 / K) / (2 * (Real.log X) ^ 2)) ^ κ *
      average S a M a₀ (1 / K) ≤ average S a M a₀ (2 * (Real.log X) ^ 2)) :
    Real.exp (-1 - κ * Real.log (K * (2 * (Real.log X) ^ 2))) / 2 ≤ a₀ := by
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  apply conditional_harnack_transfer_exponential a₀
    (average S a M a₀ (1 / K)) (average S a M a₀ (2 * (Real.log X) ^ 2))
    K (2 * (Real.log X) ^ 2) κ hK (by positivity) hearly hharnack
  exact average_at_log_square S a M a₀ X ha₀ hX hcard ha hM

end Squares.LowerBound
