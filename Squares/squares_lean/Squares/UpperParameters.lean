import Squares.ArithmeticApproximation
import Squares.Witness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Eventual upper-bound parameter conditions

This file checks the manuscript's choice `Y = sqrt(log H / log log H)`.
The threshold may depend on the fixed positive constant `c`.
-/

open Filter
open scoped Topology

namespace Squares.UpperParameters

noncomputable def parameterY (H : ℝ) : ℝ :=
  Real.sqrt (Real.log H / Real.log (Real.log H))

theorem tendsto_sqrt : Tendsto Real.sqrt atTop atTop := by
  change Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop
  simpa only [Real.sqrt_eq_rpow] using
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))

theorem tendsto_loglog : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem tendsto_parameterY : Tendsto parameterY atTop atTop := by
  have hratio : Tendsto (fun H : ℝ => Real.log H / Real.log (Real.log H)) atTop atTop := by
    have h := (tendsto_exp_div_rpow_atTop 1).comp tendsto_loglog
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
    simp only [Function.comp_apply, Real.rpow_one, Real.exp_log (Real.log_pos hH)]
  exact tendsto_sqrt.comp hratio

theorem parameterY_pos {H : ℝ} (hH : 1 < H) (hL : 0 < Real.log (Real.log H)) :
    0 < parameterY H := Real.sqrt_pos.mpr (div_pos (Real.log_pos hH) hL)

theorem parameterY_sq {H : ℝ} (hH : 1 < H) (hL : 0 < Real.log (Real.log H)) :
    parameterY H ^ 2 = Real.log H / Real.log (Real.log H) :=
  Real.sq_sqrt (div_nonneg (Real.log_pos hH).le hL.le)

theorem log_parameterY {H : ℝ} (hH : 1 < H) (hL : 0 < Real.log (Real.log H)) :
    Real.log (parameterY H) =
      (Real.log (Real.log H) - Real.log (Real.log (Real.log H))) / 2 := by
  rw [parameterY, Real.log_sqrt (div_nonneg (Real.log_pos hH).le hL.le),
    Real.log_div (Real.log_pos hH).ne' hL.ne']

/-- The lower mass cutoff eventually has a sufficiently strong rough rate. -/
theorem eventually_rate {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, c / parameterY H ≤
      parameterY H ^ (-(1 / 2 : ℝ)) / (2 * Real.log (parameterY H)) := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (div_pos (by norm_num) (mul_pos (by norm_num) hc) : 0 < 1 / (2 * c))
  filter_upwards [tendsto_parameterY.eventually hsmall,
    tendsto_parameterY.eventually_gt_atTop 1] with H hsmall hY
  have hY0 : 0 < parameterY H := zero_lt_one.trans hY
  have hlog : 0 < Real.log (parameterY H) := Real.log_pos hY
  have hs : 0 < Real.sqrt (parameterY H) := Real.sqrt_pos.mpr hY0
  have hsmall' : Real.log (parameterY H) ≤ (1 / (2 * c)) * Real.sqrt (parameterY H) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlog,
      abs_of_pos (Real.rpow_pos_of_pos hY0 (1 / 2)), ← Real.sqrt_eq_rpow, abs_of_pos hs] using hsmall
  have hrate : c * (2 * Real.log (parameterY H)) ≤ Real.sqrt (parameterY H) := by
    have h := mul_le_mul_of_nonneg_left hsmall' (show (0 : ℝ) ≤ 2 * c by positivity)
    field_simp at h
    nlinarith only [h]
  rw [Real.rpow_neg hY0.le, ← Real.sqrt_eq_rpow]
  apply (div_le_div_iff₀ hY0 (mul_pos (by norm_num) hlog)).mpr
  have hid : parameterY H * (Real.sqrt (parameterY H))⁻¹ = Real.sqrt (parameterY H) := by
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hs.ne').mpr
    exact (Real.mul_self_sqrt hY0.le).symm
  simpa only [mul_comm ((Real.sqrt (parameterY H))⁻¹), hid] using hrate

/-- The logarithmic balance used in the tail estimate holds eventually. -/
theorem eventually_balance :
    ∀ᶠ H : ℝ in atTop, Real.log H / (8 * parameterY H) ≤
      (parameterY H / 2) * Real.log (parameterY H) := by
  have hsmall := Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_loglog.eventually_gt_atTop 0,
    tendsto_loglog.eventually hsmall] with H hH hL hsmall
  have hY := parameterY_pos hH hL
  have hsmall' : Real.log (Real.log (Real.log H)) ≤ Real.log (Real.log H) / 2 := by
    have h := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, id_eq, abs_of_pos hL] using hsmall)
    linarith
  have hlogY := log_parameterY hH hL
  have hA : Real.log H = parameterY H ^ 2 * Real.log (Real.log H) := by
    rw [parameterY_sq hH hL, div_mul_cancel₀ _ hL.ne']
  apply (div_le_iff₀ (mul_pos (by norm_num) hY)).mpr
  have h : Real.log (Real.log H) ≤ 4 * Real.log (parameterY H) := by linarith
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg (parameterY H))
  nlinarith only [hm, hA]

theorem log_div_parameterY {H : ℝ} (hH : 1 < H) (_hL : 0 < Real.log (Real.log H)) :
    Real.log H / parameterY H =
      Real.sqrt (Real.log H) * Real.sqrt (Real.log (Real.log H)) := by
  have hA := Real.log_pos hH
  have hs := Real.sqrt_pos.mpr hA
  rw [parameterY, Real.sqrt_div hA.le]
  field_simp
  have hm := congrArg (fun x : ℝ => x * Real.sqrt (Real.log (Real.log H)))
    (Real.sq_sqrt hA.le)
  dsimp only at hm
  nlinarith only [hm]

/-- The elementary completion-tail factor is eventually absorbed into
`H^(-c/(16Y))`. -/
theorem eventually_absorb {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, Real.log (2 * Real.sqrt 2) +
      TailProduct.tailConstant * Real.sqrt (Real.log H) ≤
      (c / (16 * parameterY H)) * Real.log H := by
  have hcoef := (Filter.Tendsto.const_mul_atTop (div_pos hc (by norm_num : (0 : ℝ) < 16))
    (tendsto_sqrt.comp tendsto_loglog)).eventually
      (eventually_ge_atTop (|Real.log (2 * Real.sqrt 2)| + TailProduct.tailConstant))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_loglog.eventually_gt_atTop 0, hcoef] with H hH hA1 hL hcoef
  have hs1 : 1 ≤ Real.sqrt (Real.log H) := by
    simpa using Real.sqrt_le_sqrt hA1
  have hlog : Real.log (2 * Real.sqrt 2) ≤
      |Real.log (2 * Real.sqrt 2)| * Real.sqrt (Real.log H) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs1)
  calc
    _ ≤ (|Real.log (2 * Real.sqrt 2)| + TailProduct.tailConstant) * Real.sqrt (Real.log H) := by
      nlinarith only [hlog]
    _ ≤ ((c / 16) * Real.sqrt (Real.log (Real.log H))) * Real.sqrt (Real.log H) :=
      mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show c / (16 * parameterY H) * Real.log H =
        (c / 16) * (Real.log H / parameterY H) by ring, log_div_parameterY hH hL]
      ring

/-- All scale-dependent hypotheses required by the arithmetic upper bound. -/
theorem eventually_arithmetic_parameters {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop,
      1 < H ∧ 2 ≤ parameterY H ∧ 2 ≤ Real.log (parameterY H) ∧
      2 * PrimeEstimates.primeConstant ≤ parameterY H ∧
      c / parameterY H ≤ parameterY H ^ (-(1 / 2 : ℝ)) / (2 * Real.log (parameterY H)) ∧
      Real.log H / (8 * parameterY H) ≤ (parameterY H / 2) * Real.log (parameterY H) ∧
      Real.log (2 * Real.sqrt 2) + TailProduct.tailConstant * Real.sqrt (Real.log H) ≤
        (c / (16 * parameterY H)) * Real.log H := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_parameterY.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp tendsto_parameterY).eventually (eventually_ge_atTop 2),
    tendsto_parameterY.eventually (eventually_ge_atTop (2 * PrimeEstimates.primeConstant)),
    eventually_rate hc, eventually_balance, eventually_absorb hc] with H hH hY hlog hlarge hrate hbal habs
  exact ⟨hH, hY, hlog, hlarge, hrate, hbal, habs⟩

/-- Uniform eventual bound for the actual complete-sum average. -/
theorem eventually_completeAverage_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (hcsmall : 3 * PrimeEstimates.primeConstant * c ≤ 1) :
    ∀ᶠ H : ℝ in atTop, ∀ (q a : ℕ) [NeZero q], a.Coprime q → (q : ℝ) ≤ H →
      ‖ArithmeticApproximation.completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊
        (ArithmeticWeights.averagedWeight c (parameterY H)) -
        (ArithmeticWeights.averagedWeight c (parameterY H) (DivisorRoot.D q) : ℂ)‖ ≤
      (6 * Real.sqrt 2 * PrimeEstimates.primeConstant * c) *
        ArithmeticWeights.averagedWeight c (parameterY H) (DivisorRoot.D q) +
        H ^ (-c / (16 * parameterY H)) := by
  filter_upwards [eventually_arithmetic_parameters hc] with H h
  obtain ⟨hH, hY, hlog, hlarge, hrate, hbalance, habsorb⟩ := h
  intro q a hq ha hqH
  have ht := ArithmeticApproximation.completeAverage_completion_error_small q a ha hc
    (by linarith : 1 < parameterY H) hH hqH hrate hbalance habsorb
  have hm := ArithmeticApproximation.completedAverage_bound q a ha hc hc1 hY hlog hlarge hcsmall
  have htri := dist_triangle
    (ArithmeticApproximation.completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊
      (ArithmeticWeights.averagedWeight c (parameterY H)))
    (ArithmeticApproximation.completedAverage q a (ArithmeticWeights.averagedWeight c (parameterY H)))
    (ArithmeticWeights.averagedWeight c (parameterY H) (DivisorRoot.D q) : ℂ)
  simp only [dist_eq_norm] at htri
  linarith

theorem log_div_parameterY_eq_scale {H : ℝ} (hH : 1 < H)
    (hL : 0 < Real.log (Real.log H)) :
    Real.log H / parameterY H = Real.sqrt (Real.log H * Real.log (Real.log H)) := by
  rw [log_div_parameterY hH hL, Real.sqrt_mul (Real.log_pos hH).le]

theorem parameter_power_eq_exp {H d : ℝ} (hH : 1 < H)
    (hL : 0 < Real.log (Real.log H)) :
    H ^ (-d / parameterY H) = Real.exp (-d * Real.sqrt (Real.log H * Real.log (Real.log H))) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hH), ← log_div_parameterY_eq_scale hH hL]
  congr 1
  ring

/-- Any fixed smaller power of `H` is absorbed by the main Gaussian height
times the desired stretched exponential. -/
theorem eventually_power_error {d t : ℝ} (_hd : 0 < d) (ht : t < 1) :
    ∀ᶠ H : ℝ in atTop, H ^ t ≤
      H * Real.exp (-d * Real.sqrt (Real.log H * Real.log (Real.log H))) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_loglog.eventually_gt_atTop 0,
    tendsto_parameterY.eventually (eventually_ge_atTop (d / (1 - t)))] with H hH hL hY
  have hY0 := parameterY_pos hH hL
  have hdY : d / parameterY H ≤ 1 - t := by
    apply (div_le_iff₀ hY0).mpr
    have h := (div_le_iff₀ (sub_pos.mpr ht)).mp hY
    nlinarith only [h]
  have he : Real.log H * t ≤ Real.log H - d * Real.sqrt (Real.log H * Real.log (Real.log H)) := by
    rw [← log_div_parameterY_eq_scale hH hL]
    have h := mul_le_mul_of_nonneg_right hdY (Real.log_pos hH).le
    ring_nf at h ⊢
    linarith only [h]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hH)]
  calc
    _ ≤ Real.exp (Real.log H - d * Real.sqrt (Real.log H * Real.log (Real.log H))) :=
      Real.exp_le_exp.mpr he
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (zero_lt_one.trans hH)]; congr 2; ring

/-- Both polynomial error scales occurring in the construction are harmless. -/
theorem eventually_polynomial_errors {d : ℝ} (hd : 0 < d) :
    ∀ᶠ H : ℝ in atTop,
      H ^ (3 / 4 : ℝ) ≤ H * Real.exp (-d * Real.sqrt (Real.log H * Real.log (Real.log H))) ∧
      H ^ (1 / 4 : ℝ) ≤ H * Real.exp (-d * Real.sqrt (Real.log H * Real.log (Real.log H))) :=
  (eventually_power_error hd (by norm_num : (3 / 4 : ℝ) < 1)).and
    (eventually_power_error hd (by norm_num : (1 / 4 : ℝ) < 1))

theorem eventually_negative_power_error {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    ∀ᶠ H : ℝ in atTop, H ^ (-t) ≤
      Real.exp (-d * Real.sqrt (Real.log H * Real.log (Real.log H))) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_power_error (t := 1 - t) hd (by linarith)] with H hH h
  have hH0 : 0 < H := zero_lt_one.trans hH
  rw [show 1 - t = 1 + (-t) by ring, Real.rpow_add hH0, Real.rpow_one] at h
  exact (mul_le_mul_left hH0).mp h

/-- A fixed prefactor in a decaying power can also be absorbed. -/
theorem eventually_constant_negative_power_error (C : ℝ) {d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) :
    ∀ᶠ H : ℝ in atTop, C * H ^ (-t) ≤
      Real.exp (-d * Real.sqrt (Real.log H * Real.log (Real.log H))) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (half_pos ht)).eventually (eventually_ge_atTop C),
    eventually_negative_power_error hd (half_pos ht)] with H hH hC htail
  calc
    C * H ^ (-t) ≤ H ^ (t / 2) * H ^ (-t) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hH _).le
    _ = H ^ (-(t / 2)) := by rw [← Real.rpow_add hH]; congr 1; ring
    _ ≤ _ := htail

/-- The square of the actual integer dilation cutoff has the required cost. -/
theorem cutoff_sq_le {H : ℝ} (hH : 0 ≤ H) :
    (⌊H ^ (1 / 8 : ℝ)⌋₊ : ℝ) ^ 2 ≤ H ^ (1 / 4 : ℝ) := by
  have h := Nat.floor_le (Real.rpow_nonneg hH (1 / 8))
  calc
    (⌊H ^ (1 / 8 : ℝ)⌋₊ : ℝ) ^ 2 ≤ (H ^ (1 / 8 : ℝ)) ^ 2 := by
      nlinarith [(Nat.cast_nonneg ⌊H ^ (1 / 8 : ℝ)⌋₊ : (0 : ℝ) ≤ (⌊H ^ (1 / 8 : ℝ)⌋₊ : ℝ))]
    _ = H ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hH]
      norm_num

/-- All finite analytic errors have the `H^(3/4)` scale once the Gaussian
tail has the elementary bound `E*H^(5/4) ≤ 1`. -/
theorem analytic_error_le_power {C H E : ℝ} (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hE : 0 ≤ E) (htail : E * H ^ (5 / 4 : ℝ) ≤ 1) :
    (C * Real.sqrt H + 1 + E * (1 + Real.sqrt (2 * Real.pi) * H)) *
      (⌊H ^ (1 / 8 : ℝ)⌋₊ : ℝ) ^ 2 ≤
      (C + 2 + Real.sqrt (2 * Real.pi)) * H ^ (3 / 4 : ℝ) := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have h14 : 0 ≤ H ^ (1 / 4 : ℝ) := (Real.rpow_pos_of_pos hH0 _).le
  have h34 : 1 ≤ H ^ (3 / 4 : ℝ) := Real.one_le_rpow hH (by norm_num)
  have h1434 : H ^ (1 / 4 : ℝ) ≤ H ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have h1454 : H ^ (1 / 4 : ℝ) ≤ H ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hEt : E * H ^ (1 / 4 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1454 hE).trans htail
  have heq1 : Real.sqrt H * H ^ (1 / 4 : ℝ) = H ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH0]
    norm_num
  have heq2 : H * H ^ (1 / 4 : ℝ) = H ^ (5 / 4 : ℝ) := by
    calc
      H * H ^ (1 / 4 : ℝ) = H ^ (1 : ℝ) * H ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = H ^ ((1 : ℝ) + 1 / 4) := (Real.rpow_add hH0 _ _).symm
      _ = H ^ (5 / 4 : ℝ) := by norm_num
  have hsqrt : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  calc
    _ ≤ (C * Real.sqrt H + 1 + E * (1 + Real.sqrt (2 * Real.pi) * H)) * H ^ (1 / 4 : ℝ) := by
      apply mul_le_mul_of_nonneg_left (cutoff_sq_le hH0.le)
      positivity
    _ = C * H ^ (3 / 4 : ℝ) + H ^ (1 / 4 : ℝ) + E * H ^ (1 / 4 : ℝ) +
        Real.sqrt (2 * Real.pi) * (E * H ^ (5 / 4 : ℝ)) := by
      rw [← heq1, ← heq2]
      ring
    _ ≤ C * H ^ (3 / 4 : ℝ) + H ^ (3 / 4 : ℝ) + 1 + Real.sqrt (2 * Real.pi) := by
      have hs := mul_le_mul_of_nonneg_left htail hsqrt
      nlinarith only [h1434, hEt, hs]
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left h34 hsqrt
      nlinarith only [h34, hs]

/-- A concrete small positive constant meeting every arithmetic restriction. -/
noncomputable def arithmeticConstant : ℝ :=
  1 / (24 * (PrimeEstimates.primeConstant + 1))

theorem arithmeticConstant_bounds :
    0 < arithmeticConstant ∧ arithmeticConstant ≤ 1 / 2 ∧
    3 * PrimeEstimates.primeConstant * arithmeticConstant ≤ 1 ∧
    6 * Real.sqrt 2 * PrimeEstimates.primeConstant * arithmeticConstant ≤ 1 / 2 := by
  have hC := PrimeEstimates.primeConstant_pos
  have hc : 0 < arithmeticConstant := by unfold arithmeticConstant; positivity
  have hid : 24 * (PrimeEstimates.primeConstant + 1) * arithmeticConstant = 1 := by
    unfold arithmeticConstant
    field_simp
  have hs : Real.sqrt 2 ≤ 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨hc, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hC.le hc.le]
  · nlinarith
  · have h := mul_le_mul_of_nonneg_right hs
      (show 0 ≤ 6 * PrimeEstimates.primeConstant * arithmeticConstant by positivity)
    nlinarith only [h, hid, hc]

/-- The completed average lies in the required quarter sector, while its
truncation has a uniformly small absolute error, for every denominator `q ≤ H`. -/
theorem eventually_major_arc {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (hcsmall : 3 * PrimeEstimates.primeConstant * c ≤ 1)
    (hcsector : 6 * Real.sqrt 2 * PrimeEstimates.primeConstant * c ≤ 1 / 2) :
    ∀ᶠ H : ℝ in atTop, ∀ (q a : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩;
      (q : ℝ) ≤ H → a.Coprime q →
        InQuarterSector (ArithmeticApproximation.completedAverage q a
          (ArithmeticWeights.averagedWeight c (parameterY H))) ∧
        ‖ArithmeticApproximation.completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊
            (ArithmeticWeights.averagedWeight c (parameterY H)) -
          ArithmeticApproximation.completedAverage q a
            (ArithmeticWeights.averagedWeight c (parameterY H))‖ ≤
          Real.exp (-(c / 16) * Real.sqrt (Real.log H * Real.log (Real.log H))) := by
  filter_upwards [eventually_arithmetic_parameters hc,
    tendsto_loglog.eventually_gt_atTop 0] with H h hL
  obtain ⟨hH, hY, hlog, hlarge, hrate, hbalance, habsorb⟩ := h
  intro q a hq hqH ha
  letI : NeZero q := ⟨hq.ne'⟩
  have hY1 : 1 < parameterY H := by linarith
  constructor
  · apply quarterSector_of_close
    have hm := ArithmeticApproximation.completedAverage_bound q a ha hc hc1 hY hlog hlarge hcsmall
    have hb := (ArithmeticWeights.averagedWeight_bounds hc hY1
      (DivisorRoot.D_ne_zero hq.ne')).1.le
    have hmul := mul_le_mul_of_nonneg_right hcsector hb
    exact hm.trans (by simpa only [one_div, inv_mul_eq_div] using hmul)
  · have ht := ArithmeticApproximation.completeAverage_completion_error_small q a ha hc
      hY1 hH hqH hrate hbalance habsorb
    have heq : -c / (16 * parameterY H) = -(c / 16) / parameterY H := by ring
    rw [heq, parameter_power_eq_exp hH hL] at ht
    exact ht

/-- The uniform major-arc hypotheses for the explicit fixed constant. -/
theorem eventually_major_arc_fixed :
    ∀ᶠ H : ℝ in atTop, ∀ (q a : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩;
      (q : ℝ) ≤ H → a.Coprime q →
        InQuarterSector (ArithmeticApproximation.completedAverage q a
          (ArithmeticWeights.averagedWeight arithmeticConstant (parameterY H))) ∧
        ‖ArithmeticApproximation.completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊
            (ArithmeticWeights.averagedWeight arithmeticConstant (parameterY H)) -
          ArithmeticApproximation.completedAverage q a
            (ArithmeticWeights.averagedWeight arithmeticConstant (parameterY H))‖ ≤
          Real.exp (-(arithmeticConstant / 16) *
            Real.sqrt (Real.log H * Real.log (Real.log H))) :=
  eventually_major_arc arithmeticConstant_bounds.1 arithmeticConstant_bounds.2.1
    arithmeticConstant_bounds.2.2.1 arithmeticConstant_bounds.2.2.2

end Squares.UpperParameters
