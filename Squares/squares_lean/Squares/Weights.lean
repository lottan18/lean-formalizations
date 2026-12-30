import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-!
# Averaged divisibility weights

This file proves the analytic mechanism behind the manuscript's averaged weights.
`average k f` is the integral against the Beta(k,1) density.  `beta A B u`
is `exp (-A - B*u)`, so the manuscript's individual weights are obtained by
`A = (c₀/Y) * log d₁` and `B = log d₂ / (2*log Y)`.

The analytic statements below do not assume a prime-sum estimate or the final
divisor estimate.  The arithmetic estimates providing those inputs are separate.
-/

open MeasureTheory Set
open scoped BigOperators Interval

namespace Squares.Weights

/-- Averaging with density `k * u^(k-1)` on the unit interval. -/
noncomputable def average (k : ℝ) (f : ℝ → ℝ) : ℝ :=
  k * ∫ u in (0 : ℝ)..1, f u * u ^ (k - 1)

/-- The completely multiplicative family, written in logarithmic coordinates. -/
noncomputable def beta (A B u : ℝ) : ℝ := Real.exp (-A - B * u)

theorem beta_pos (A B u : ℝ) : 0 < beta A B u := Real.exp_pos _

theorem beta_le_one {A B u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) :
    beta A B u ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have := mul_nonneg hB hu
  linarith

theorem beta_antitone {A B : ℝ} (hB : 0 ≤ B) : Antitone (beta A B) := by
  intro u v huv
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left huv hB
  linarith

theorem beta_add (A₁ A₂ B₁ B₂ u : ℝ) :
    beta (A₁ + A₂) (B₁ + B₂) u = beta A₁ B₁ u * beta A₂ B₂ u := by
  unfold beta
  rw [← Real.exp_add]
  congr 1
  ring

/-- Conversion from logarithmic coordinates back to the product of real
powers occurring in the manuscript. -/
theorem beta_eq_powers {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (a b u : ℝ) :
    beta (a * Real.log d₁) (b * Real.log d₂) u = d₁ ^ (-a) * d₂ ^ (-b * u) := by
  unfold beta
  rw [Real.rpow_def_of_pos hd₁, Real.rpow_def_of_pos hd₂, ← Real.exp_add]
  congr 1
  ring

/-- Once the rough-part exponent is at least the smooth-part exponent,
both factors are bounded by the same power of `d₁*d₂`. -/
theorem beta_power_bound {d₁ d₂ a b u : ℝ} (hd₁ : 0 < d₁) (hd₂ : 1 ≤ d₂)
    (h_rate : a ≤ b * u) :
    beta (a * Real.log d₁) (b * Real.log d₂) u ≤ (d₁ * d₂) ^ (-a) := by
  have hd₂0 : 0 < d₂ := lt_of_lt_of_le zero_lt_one hd₂
  unfold beta
  rw [Real.rpow_def_of_pos (mul_pos hd₁ hd₂0), Real.log_mul hd₁.ne' hd₂0.ne']
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right h_rate (Real.log_nonneg hd₂)
  nlinarith

theorem continuous_beta (A B : ℝ) : Continuous (beta A B) := by
  unfold beta
  fun_prop

theorem weighted_intervalIntegrable {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun u => f u * u ^ (k - 1)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < k - 1)).continuousOn_mul
    hf.continuousOn

theorem density_integral {k : ℝ} (hk : 0 < k) {t : ℝ} (_ht : 0 ≤ t) :
    k * (∫ u in (0 : ℝ)..t, u ^ (k - 1)) = t ^ k := by
  rw [integral_rpow (Or.inl (by linarith : -1 < k - 1))]
  simp only [sub_add_cancel, Real.zero_rpow hk.ne', sub_zero]
  field_simp [hk.ne']

theorem average_one {k : ℝ} (hk : 0 < k) : average k (fun _ => 1) = 1 := by
  simpa [average] using density_integral hk (t := 1) zero_le_one

theorem average_const {k : ℝ} (hk : 0 < k) (c : ℝ) :
    average k (fun _ => c) = c := by
  unfold average
  rw [intervalIntegral.integral_const_mul]
  have h := density_integral hk (t := 1) zero_le_one
  simp only [Real.one_rpow] at h
  calc
    k * (c * ∫ u in (0 : ℝ)..1, u ^ (k - 1)) =
      c * (k * ∫ u in (0 : ℝ)..1, u ^ (k - 1)) := by ring
    _ = c := by rw [h, mul_one]

theorem average_nonneg {k : ℝ} (hk : 0 ≤ k) {f : ℝ → ℝ}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u) : 0 ≤ average k f := by
  apply mul_nonneg hk
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  exact mul_nonneg (hf u hu) (Real.rpow_nonneg hu.1 _)

theorem average_mono {k : ℝ} (hk : 0 ≤ k) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun u => f u * u ^ (k - 1)) volume 0 1)
    (hg : IntervalIntegrable (fun u => g u * u ^ (k - 1)) volume 0 1)
    (hfg : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ g u) : average k f ≤ average k g := by
  apply mul_le_mul_of_nonneg_left _ hk
  apply intervalIntegral.integral_mono_on zero_le_one hf hg
  intro u hu
  exact mul_le_mul_of_nonneg_right (hfg u hu) (Real.rpow_nonneg hu.1 _)

theorem average_beta_bounds {k A B : ℝ} (hk : 0 < k) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 < average k (beta A B) ∧ average k (beta A B) ≤ 1 := by
  have hi := weighted_intervalIntegrable hk (continuous_beta A B) 0 1
  have hlo : beta A B 1 ≤ average k (beta A B) := by
    rw [← average_const hk (beta A B 1)]
    apply average_mono hk.le (weighted_intervalIntegrable hk continuous_const 0 1) hi
    intro u hu
    exact beta_antitone hB hu.2
  refine ⟨lt_of_lt_of_le (beta_pos A B 1) hlo, ?_⟩
  rw [← average_one hk]
  apply average_mono hk.le hi (weighted_intervalIntegrable hk continuous_const 0 1)
  intro u hu
  exact beta_le_one hA hB hu.1

theorem average_beta_zero {k : ℝ} (hk : 0 < k) : average k (beta 0 0) = 1 := by
  have h : beta 0 0 = (fun _ => 1) := by funext u; simp [beta]
  rw [h]
  exact average_one hk

/-- Splitting at `t`: a function bounded by one everywhere and by `d` after
`t` has average at most `t^k + d`.  This is the tail-splitting step of the
averaged-weights lemma, before choosing the paper's parameters. -/
theorem average_tail_split {k t d : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 0 ≤ d) {f : ℝ → ℝ} (hf : Continuous f)
    (hsmall : ∀ u ∈ Icc (0 : ℝ) t, f u ≤ 1)
    (hlarge : ∀ u ∈ Icc t 1, f u ≤ d) :
    average k f ≤ t ^ k + d := by
  have hip : IntervalIntegrable (fun u : ℝ => u ^ (k - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hs : k * (∫ u in (0 : ℝ)..t, f u * u ^ (k - 1)) ≤ t ^ k := by
    rw [← density_integral hk ht0]
    apply mul_le_mul_of_nonneg_left _ hk.le
    apply intervalIntegral.integral_mono_on ht0
      (weighted_intervalIntegrable hk hf 0 t)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    intro u hu
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu.1 _) (hsmall u hu)
  have hl : k * (∫ u in t..1, f u * u ^ (k - 1)) ≤ d := by
    calc
      k * (∫ u in t..1, f u * u ^ (k - 1))
          ≤ k * (∫ u in t..1, d * u ^ (k - 1)) := by
            apply mul_le_mul_of_nonneg_left _ hk.le
            apply intervalIntegral.integral_mono_on ht1
              (weighted_intervalIntegrable hk hf t 1)
              (weighted_intervalIntegrable hk continuous_const t 1)
            intro u hu
            exact mul_le_mul_of_nonneg_right (hlarge u hu)
              (Real.rpow_nonneg (ht0.trans hu.1) _)
      _ = d * (k * (∫ u in t..1, u ^ (k - 1))) := by
            rw [intervalIntegral.integral_const_mul]
            ring
      _ ≤ d * (k * (∫ u in (0 : ℝ)..1, u ^ (k - 1))) := by
            apply mul_le_mul_of_nonneg_left _ hd
            apply mul_le_mul_of_nonneg_left _ hk.le
            apply intervalIntegral.integral_mono_interval ht0 ht1 le_rfl _ hip
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact Real.rpow_nonneg hu.1.le _
      _ = d := by rw [density_integral hk zero_le_one, Real.one_rpow, mul_one]
  unfold average
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (weighted_intervalIntegrable hk hf 0 t) (weighted_intervalIntegrable hk hf t 1), mul_add]
  exact add_le_add hs hl

/-- An explicit tail bound for the logarithmic form of the paper's weights. -/
theorem average_beta_tail {k A B t : ℝ} (hk : 0 < k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    average k (beta A B) ≤ t ^ k + beta A B t := by
  apply average_tail_split hk ht0 ht1 (beta_pos A B t).le (continuous_beta A B)
  · intro u hu
    exact beta_le_one hA hB hu.1
  · intro u hu
    exact beta_antitone hB hu.1

/-- The quantitative split used in the paper before its asymptotic
parameter choices: the two contributions are `t^k` and `d^(-a)`. -/
theorem average_beta_product_tail {k d₁ d₂ a b t : ℝ} (hk : 0 < k)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h_rate : a ≤ b * t) :
    average k (beta (a * Real.log d₁) (b * Real.log d₂)) ≤
      t ^ k + (d₁ * d₂) ^ (-a) := by
  have htail := average_beta_tail hk (mul_nonneg ha (Real.log_nonneg hd₁))
    (mul_nonneg hb (Real.log_nonneg hd₂)) ht0 ht1
  have hpower := beta_power_bound (lt_of_lt_of_le zero_lt_one hd₁) hd₂ h_rate
  exact htail.trans (add_le_add_left hpower _)

/-- Exact change of variables for the Beta density. -/
theorem average_rescale_eq {k s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    average k (fun u => f (s * u)) =
      s ^ (-k) * (k * ∫ w in (0 : ℝ)..s, f w * w ^ (k - 1)) := by
  have hp : s ^ k = s * s ^ (k - 1) := by
    calc
      s ^ k = s ^ (1 + (k - 1)) := by congr 1; ring
      _ = s ^ (1 : ℝ) * s ^ (k - 1) := Real.rpow_add hs _ _
      _ = s * s ^ (k - 1) := by rw [Real.rpow_one]
  have heq : s ^ k * average k (fun u => f (s * u)) =
      k * ∫ w in (0 : ℝ)..s, f w * w ^ (k - 1) := by
    calc
      s ^ k * average k (fun u => f (s * u)) =
          k * ∫ u in (0 : ℝ)..1, s ^ k * (f (s * u) * u ^ (k - 1)) := by
            rw [intervalIntegral.integral_const_mul]
            unfold average
            ring
      _ = k * ∫ u in (0 : ℝ)..1, s * (f (s * u) * (s * u) ^ (k - 1)) := by
            congr 1
            apply intervalIntegral.integral_congr
            intro u hu
            have hu0 : 0 ≤ u := by simpa using hu.1
            dsimp only
            rw [Real.mul_rpow hs.le hu0, hp]
            ring
      _ = k * (s * ∫ u in (0 : ℝ)..1, f (s * u) * (s * u) ^ (k - 1)) := by
            rw [intervalIntegral.integral_const_mul]
      _ = k * ∫ w in (0 : ℝ)..s, f w * w ^ (k - 1) := by
            congr 1
            simpa only [smul_eq_mul, mul_zero, mul_one] using
              (intervalIntegral.smul_integral_comp_mul_left
                (fun w => f w * w ^ (k - 1)) s (a := 0) (b := 1))
  calc
    average k (fun u => f (s * u)) =
        (k * ∫ w in (0 : ℝ)..s, f w * w ^ (k - 1)) / s ^ k := by
          apply (eq_div_iff (Real.rpow_pos_of_pos hs k).ne').mpr
          nlinarith only [heq]
    _ = s ^ (-k) * (k * ∫ w in (0 : ℝ)..s, f w * w ^ (k - 1)) := by
          rw [Real.rpow_neg hs.le]
          ring

/-- The central reweighting inequality: changing `u` to `s*u` costs at most
`s^(-k)`, independently of the decay rate of the nonnegative function. -/
theorem average_rescale_le {k s : ℝ} (hk : 0 < k) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u) :
    average k (fun u => f (s * u)) ≤ s ^ (-k) * average k f := by
  rw [average_rescale_eq hs0]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hs0 _).le
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply intervalIntegral.integral_mono_interval le_rfl hs0.le hs1 _
    (weighted_intervalIntegrable hk hf 0 1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_nonneg (hf0 u ⟨hu.1.le, hu.2⟩) (Real.rpow_nonneg hu.1.le _)

theorem average_beta_rescale_bounds {k A B s : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    average k (beta A B) ≤ average k (fun u => beta A B (s * u)) ∧
      average k (fun u => beta A B (s * u)) ≤ s ^ (-k) * average k (beta A B) := by
  constructor
  · apply average_mono hk.le
      (weighted_intervalIntegrable hk (continuous_beta A B) 0 1)
      (weighted_intervalIntegrable hk ((continuous_beta A B).comp (continuous_const.mul continuous_id)) 0 1)
    intro u hu
    apply beta_antitone hB
    exact mul_le_of_le_one_left hu.1 hs1
  · exact average_rescale_le hk hs0 hs1 (continuous_beta A B)
      (fun u _ => (beta_pos A B u).le)

/-- Algebraic absorption of the large-prime exponential error into a
small rescaling of the parameter. -/
theorem beta_absorb_error {A B u E K ε : ℝ} (hE : E ≤ K + ε * B * u) :
    beta A B u * (Real.exp E - 1) ≤
      Real.exp K * beta A B ((1 - ε) * u) - beta A B u := by
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (beta_pos A B u).le
  have heq : beta A B u * Real.exp (K + ε * B * u) =
      Real.exp K * beta A B ((1 - ε) * u) := by
    unfold beta
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  nlinarith

theorem average_const_mul (k c : ℝ) (f : ℝ → ℝ) :
    average k (fun u => c * f u) = c * average k f := by
  unfold average
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem average_sub {k : ℝ} (hk : 0 < k) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    average k (fun u => f u - g u) = average k f - average k g := by
  unfold average
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub
    (weighted_intervalIntegrable hk hf 0 1) (weighted_intervalIntegrable hk hg 0 1)]
  ring

/-- The precise relative error estimate resulting from the manuscript's
rescaling argument. The input bound on `E` is what the small-prime and
large-prime estimates must establish. -/
theorem average_beta_error_le {k A B K ε : ℝ} (hk : 0 < k)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {E : ℝ → ℝ} (hE : Continuous E)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, E u ≤ K + ε * B * u) :
    average k (fun u => beta A B u * (Real.exp (E u) - 1)) ≤
      (Real.exp K * (1 - ε) ^ (-k) - 1) * average k (beta A B) := by
  have hs0 : 0 < 1 - ε := by linarith
  have hs1 : 1 - ε ≤ 1 := by linarith
  have hc : Continuous (fun u => beta A B ((1 - ε) * u)) :=
    (continuous_beta A B).comp (continuous_const.mul continuous_id)
  have hm : average k (fun u => beta A B u * (Real.exp (E u) - 1)) ≤
      average k (fun u => Real.exp K * beta A B ((1 - ε) * u) - beta A B u) := by
    apply average_mono hk.le
      (weighted_intervalIntegrable hk ((continuous_beta A B).mul
        (hE.rexp.sub continuous_const)) 0 1)
      (weighted_intervalIntegrable hk ((continuous_const.mul hc).sub
        (continuous_beta A B)) 0 1)
    intro u hu
    exact beta_absorb_error (hbound u hu)
  rw [average_sub hk (continuous_const.mul hc) (continuous_beta A B),
    average_const_mul] at hm
  have hr := average_rescale_le hk hs0 hs1 (continuous_beta A B)
    (fun u _ => (beta_pos A B u).le)
  have hexp := Real.exp_pos K
  nlinarith

/-- An explicit bound for the rescaling cost, replacing the asymptotic
expansion in the manuscript. -/
theorem rescale_cost_le_exp {k ε : ℝ} (hk : 0 ≤ k) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (1 - ε) ^ (-k) ≤ Real.exp (2 * k * ε) := by
  have hs : 0 < 1 - ε := by linarith
  have hinv : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_eq_one_div, div_le_iff₀ hs]
    have hprod := mul_nonneg hε0 (show 0 ≤ 1 - 2 * ε by linarith)
    nlinarith
  have hlog := Real.one_sub_inv_le_log_of_pos hs
  have hneg : -Real.log (1 - ε) ≤ 2 * ε := by linarith
  rw [Real.rpow_def_of_pos hs]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hneg hk
  nlinarith

theorem average_beta_error_le_exp {k A B K ε : ℝ} (hk : 0 < k)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) {E : ℝ → ℝ} (hE : Continuous E)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, E u ≤ K + ε * B * u) :
    average k (fun u => beta A B u * (Real.exp (E u) - 1)) ≤
      (Real.exp (K + 2 * k * ε) - 1) * average k (beta A B) := by
  have hfirst := average_beta_error_le (A := A) hk hε0 (by linarith : ε < 1) hE hbound
  have hfac := mul_le_mul_of_nonneg_left (rescale_cost_le_exp hk.le hε0 hε1)
    (Real.exp_pos K).le
  rw [← Real.exp_add] at hfac
  have hb : 0 ≤ average k (beta A B) :=
    average_nonneg hk.le (fun u _ => (beta_pos A B u).le)
  exact hfirst.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hfac 1) hb)

/-- A concrete linear relative error: for `K + 2*k*ε ≤ 1`, the cost is at
most `2*(K + 2*k*ε)`.  With the manuscript's `k=c₀Y`, `K=Cc₀`, and
`ε=C/Y`, this is `6*C*c₀`. -/
theorem average_beta_error_le_linear {k A B K ε : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hsmall : K + 2 * k * ε ≤ 1)
    {E : ℝ → ℝ} (hE : Continuous E)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, E u ≤ K + ε * B * u) :
    average k (fun u => beta A B u * (Real.exp (E u) - 1)) ≤
      (2 * (K + 2 * k * ε)) * average k (beta A B) := by
  have hx : 0 ≤ K + 2 * k * ε := by positivity
  have hfac := Real.abs_exp_sub_one_le (show |K + 2 * k * ε| ≤ 1 by
    rw [abs_of_nonneg hx]; exact hsmall)
  rw [abs_of_nonneg hx] at hfac
  have hfac' : Real.exp (K + 2 * k * ε) - 1 ≤ 2 * (K + 2 * k * ε) :=
    (le_abs_self _).trans hfac
  have hb : 0 ≤ average k (beta A B) :=
    average_nonneg hk.le (fun u _ => (beta_pos A B u).le)
  exact (average_beta_error_le_exp hk hε0 hε1 hE hbound).trans
    (mul_le_mul_of_nonneg_right hfac' hb)

theorem average_finset_sum {ι : Type*} (s : Finset ι) {k : ℝ} (hk : 0 < k)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    average k (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, average k (f i) := by
  unfold average
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum
    (fun i hi => weighted_intervalIntegrable hk (hf i hi) 0 1)]
  rw [Finset.mul_sum]

theorem abs_average_le {k : ℝ} (hk : 0 ≤ k) (f : ℝ → ℝ) :
    |average k f| ≤ average k (fun u => |f u|) := by
  unfold average
  rw [abs_mul, abs_of_nonneg hk]
  apply mul_le_mul_of_nonneg_left _ hk
  calc
    |∫ u in (0 : ℝ)..1, f u * u ^ (k - 1)|
        ≤ ∫ u in (0 : ℝ)..1, |f u * u ^ (k - 1)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ = ∫ u in (0 : ℝ)..1, |f u| * u ^ (k - 1) := by
          apply intervalIntegral.integral_congr
          intro u hu
          have hu0 : 0 ≤ u := by simpa using hu.1
          dsimp only
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0 _)]

/-- Finite weighted triangle inequality under averaging.  Taking `f r u` to
be the Möbius sum for each divisor `r` gives the passage from the pointwise
multiplicative divisor bound to the averaged divisor bound. -/
theorem sum_abs_average_le_average {ι : Type*} (s : Finset ι) {k : ℝ} (hk : 0 < k)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∑ i ∈ s, c i * |f i u| ≤ g u) :
    ∑ i ∈ s, c i * |average k (f i)| ≤ average k g := by
  calc
    ∑ i ∈ s, c i * |average k (f i)|
        ≤ ∑ i ∈ s, c i * average k (fun u => |f i u|) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (abs_average_le hk.le (f i)) (hc i hi)
    _ = average k (fun u => ∑ i ∈ s, c i * |f i u|) := by
          rw [average_finset_sum s hk (fun i u => c i * |f i u|)
            (fun i hi => continuous_const.mul (hf i hi).abs)]
          apply Finset.sum_congr rfl
          intro i hi
          exact (average_const_mul k (c i) (fun u => |f i u|)).symm
    _ ≤ average k g := by
          apply average_mono hk.le _ (weighted_intervalIntegrable hk hg 0 1) hbound
          apply weighted_intervalIntegrable hk
          exact continuous_finset_sum s (fun i hi => continuous_const.mul (hf i hi).abs)

/-- The full averaging mechanism, with its arithmetic inputs displayed:
the pointwise multiplicative estimate and the prime-error bound. -/
theorem sum_abs_average_le_linear {ι : Type*} (s : Finset ι)
    {k A B K ε : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hsmall : K + 2 * k * ε ≤ 1)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) {E : ℝ → ℝ} (hE : Continuous E)
    (hpoint : ∀ u ∈ Icc (0 : ℝ) 1,
      ∑ i ∈ s, c i * |f i u| ≤ beta A B u * (Real.exp (E u) - 1))
    (hprime : ∀ u ∈ Icc (0 : ℝ) 1, E u ≤ K + ε * B * u) :
    ∑ i ∈ s, c i * |average k (f i)| ≤
      (2 * (K + 2 * k * ε)) * average k (beta A B) := by
  exact (sum_abs_average_le_average s hk c hc f hf
    ((continuous_beta A B).mul (hE.rexp.sub continuous_const)) hpoint).trans
      (average_beta_error_le_linear hk hK hε0 hε1 hsmall hE hprime)

end Squares.Weights
