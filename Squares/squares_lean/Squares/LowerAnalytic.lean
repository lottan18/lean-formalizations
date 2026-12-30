import Squares.LowerReduction
import Squares.Harnack
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Analytic transfer in the lower bound

The exponential polynomial is entire.  Harnack's inequality is proved in
`Squares.Harnack`, not assumed here.  The remaining inputs are the positivity
and early atom coming from the local probability distributions, and the lower
bound for the rates coming from the prime valuation budget.
-/

open scoped BigOperators
open MeasureTheory Set Filter

namespace Squares.LowerAnalytic

noncomputable def exponentialPolynomial {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ : ℝ) (w : ℂ) : ℂ :=
  (a₀ : ℂ) + ∑ n ∈ S, (a n : ℂ) * Complex.exp (-(M n : ℂ) * w)

theorem exponentialPolynomial_differentiable {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ : ℝ) : Differentiable ℂ (exponentialPolynomial S a M a₀) := by
  unfold exponentialPolynomial
  fun_prop

theorem exponentialPolynomial_entire {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ : ℝ) (w : ℂ) : AnalyticAt ℂ (exponentialPolynomial S a M a₀) w :=
  (exponentialPolynomial_differentiable S a M a₀).analyticAt w

theorem exponentialPolynomial_real {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ s : ℝ) :
    (exponentialPolynomial S a M a₀ (s : ℂ)).re = LowerBound.average S a M a₀ s := by
  simp [exponentialPolynomial, LowerBound.average, Complex.exp_re]

/-- The sector comparison is a conclusion, not an input. -/
theorem average_harnack {ι : Type*} (S : Finset ι) (a M : ι → ℝ) (a₀ : ℝ)
    {κ x y : ℝ} (hκ : 1 ≤ κ) (hx : 0 < x) (hxy : x ≤ y)
    (hnonneg : ∀ w ∈ Harnack.sector κ, 0 ≤ (exponentialPolynomial S a M a₀ w).re) :
    (x / y) ^ κ * LowerBound.average S a M a₀ x ≤ LowerBound.average S a M a₀ y := by
  have h := Harnack.sector_harnack hκ
    (exponentialPolynomial_differentiable S a M a₀).differentiableOn hnonneg hx hxy
  simpa only [exponentialPolynomial_real] using h

/-- The actual witness lower bound after proving Harnack, leaving precisely
the probability-distribution and rate estimates as explicit inputs. -/
theorem witness_lower_bound_from_sector {X : ℕ} {a₀ : ℝ} {a M : ℕ → ℝ}
    (hP : IsSquareWitness X a₀ a) (hX : 2 ≤ X) {K κ : ℝ} (hK : 0 < K) (hκ : 1 ≤ κ)
    (hM : ∀ n ∈ Finset.Icc 1 X, 1 / Real.log (X : ℝ) ≤ M n)
    (hearly : Real.exp (-1) ≤ LowerBound.average (Finset.Icc 1 X) a M a₀ (1 / K))
    (htime : 1 / K ≤ 2 * (Real.log (X : ℝ)) ^ 2)
    (hnonneg : ∀ w ∈ Harnack.sector κ,
      0 ≤ (exponentialPolynomial (Finset.Icc 1 X) a M a₀ w).re) :
    Real.exp (-1 - κ * Real.log (K * (2 * (Real.log (X : ℝ)) ^ 2))) / 2 ≤ a₀ := by
  apply lower_bound_of_comparison hP hX K κ hK hM hearly
  exact average_harnack _ _ _ _ hκ (one_div_pos.mpr hK) htime hnonneg

theorem arctan_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ Real.arctan t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) ht0
    (f := fun _ : ℝ => (1 / 2 : ℝ)) (g := fun u : ℝ => 1 / (1 + u ^ 2))
    intervalIntegrable_const (intervalIntegral.intervalIntegrable_one_div_one_add_sq) (by
      intro u hu
      apply (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
      nlinarith [hu.1, hu.2])
  simpa [integral_one_div_one_add_sq] using h

noncomputable def sectorExponent (y : ℝ) : ℝ :=
  Real.pi / (2 * Real.arctan (1 / (2 * Real.sqrt y)))

theorem sectorExponent_ge_one {y : ℝ} (hy : 0 < y) : 1 ≤ sectorExponent y := by
  have ht : 0 < 1 / (2 * Real.sqrt y) := by positivity
  have ha : 0 < Real.arctan (1 / (2 * Real.sqrt y)) := by
    simpa using Real.arctan_strictMono ht
  unfold sectorExponent
  apply (le_div_iff₀ (by positivity)).mpr
  have h := Real.arctan_lt_pi_div_two (1 / (2 * Real.sqrt y))
  linarith

theorem sectorExponent_le {y : ℝ} (hy : 1 ≤ y) :
    sectorExponent y ≤ 2 * Real.pi * Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  have hsq : 1 ≤ Real.sqrt y := by
    simpa using Real.sqrt_le_sqrt hy
  have ht : 0 < 1 / (2 * Real.sqrt y) := by positivity
  have ht1 : 1 / (2 * Real.sqrt y) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ha := arctan_lower ht.le ht1
  have ha0 : 0 < Real.arctan (1 / (2 * Real.sqrt y)) := lt_of_lt_of_le (by positivity) ha
  unfold sectorExponent
  calc
    Real.pi / (2 * Real.arctan (1 / (2 * Real.sqrt y)))
        ≤ Real.pi / (1 / (2 * Real.sqrt y)) :=
          div_le_div_of_nonneg_left Real.pi_pos.le ht (by linarith)
    _ = 2 * Real.pi * Real.sqrt y := by field_simp; ring

theorem sector_angle {y : ℝ} (hy : 0 < y) :
    Real.pi / (2 * sectorExponent y) = Real.arctan (1 / (2 * Real.sqrt y)) := by
  have ht : 0 < 1 / (2 * Real.sqrt y) := by positivity
  have ha : 0 < Real.arctan (1 / (2 * Real.sqrt y)) := by
    simpa using Real.arctan_strictMono ht
  unfold sectorExponent
  field_simp [Real.pi_ne_zero, ha.ne']
  ring

/-- Conversion from the argument-defined Harnack sector to the rectangular
inequalities used in constructing the local probability distributions. -/
theorem sector_wedge {y : ℝ} (hy : 0 < y) {w : ℂ}
    (hw : w ∈ Harnack.sector (sectorExponent y)) :
    0 < w.re ∧ |w.im| ≤ w.re / (2 * Real.sqrt y) := by
  have harg : |w.arg| < Real.arctan (1 / (2 * Real.sqrt y)) := by
    simpa only [Harnack.sector, mem_setOf_eq, sector_angle hy] using hw.2
  have hhalf : |w.arg| < Real.pi / 2 := harg.trans (Real.arctan_lt_pi_div_two _)
  have hwre : 0 < w.re := (Complex.abs_arg_lt_pi_div_two_iff.mp hhalf).resolve_right hw.1
  have hargid : Real.arctan (w.im / w.re) = w.arg := by
    rw [← Complex.tan_arg]
    exact Real.arctan_tan (abs_lt.mp hhalf).1 (abs_lt.mp hhalf).2
  have hupper : w.im / w.re < 1 / (2 * Real.sqrt y) := by
    apply Real.arctan_strictMono.lt_iff_lt.mp
    rw [hargid]
    exact (abs_lt.mp harg).2
  have hlower : -(1 / (2 * Real.sqrt y)) < w.im / w.re := by
    apply Real.arctan_strictMono.lt_iff_lt.mp
    rw [Real.arctan_neg, hargid]
    exact (abs_lt.mp harg).1
  have habs : |w.im / w.re| < 1 / (2 * Real.sqrt y) := abs_lt.mpr ⟨hlower, hupper⟩
  rw [abs_div, abs_of_pos hwre] at habs
  refine ⟨hwre, ?_⟩
  have h := (div_lt_iff₀ hwre).mp habs
  convert h.le using 1; ring

theorem sector_wedge_of_le {y p : ℝ} (hy : 0 < y) (hp : 0 < p) (hpy : p ≤ y)
    {w : ℂ} (hw : w ∈ Harnack.sector (sectorExponent y)) :
    0 < w.re ∧ |w.im| ≤ w.re / (2 * Real.sqrt p) := by
  obtain ⟨hwre, hwi⟩ := sector_wedge hy hw
  refine ⟨hwre, hwi.trans ?_⟩
  apply div_le_div_of_nonneg_left hwre.le (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpy) (by norm_num)

noncomputable def primeCutoff (X : ℝ) : ℝ := 4 * Real.log X / Real.log (Real.log X)

theorem cutoff_bounds {L : ℝ} (hL : 0 < L) (hlog : 1 ≤ Real.log L) :
    1 ≤ 4 * L / Real.log L ∧ 4 * L / Real.log L ≤ 4 * L := by
  have hlog0 : 0 < Real.log L := by linarith
  have hlo := Real.log_le_sub_one_of_pos hL
  constructor
  · apply (le_div_iff₀ hlog0).mpr
    linarith
  · apply (div_le_iff₀ hlog0).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * L) (sub_nonneg.mpr hlog)]

theorem sqrt_cutoff_scaling {L : ℝ} (hL : 0 < L) (hlog : 0 < Real.log L) :
    Real.sqrt (4 * L / Real.log L) * Real.log L = 2 * Real.sqrt (L * Real.log L) := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hlog.le) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

theorem log_four_le_two : Real.log 4 ≤ 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h]
  linarith [log_two_le_one]

theorem log_time_ratio_le {L K : ℝ} (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hK : 1 ≤ K) (hKupper : K ≤ 4 * L / Real.log L) :
    Real.log (K * (2 * L ^ 2)) ≤ 6 * Real.log L := by
  have hK0 : 0 < K := by linarith
  have hKle : K ≤ 4 * L := hKupper.trans (cutoff_bounds hL hlog).2
  have hlogK := Real.log_le_log hK0 hKle
  rw [Real.log_mul (by norm_num) hL.ne'] at hlogK
  have hlogK' : Real.log K ≤ 2 + Real.log L := by linarith [log_four_le_two]
  rw [Real.log_mul hK0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  norm_num
  linarith [log_two_le_one]

theorem harnack_exponent_le {L K : ℝ} (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hK : 1 ≤ K) (hKupper : K ≤ 4 * L / Real.log L) :
    sectorExponent (4 * L / Real.log L) * Real.log (K * (2 * L ^ 2)) ≤
      24 * Real.pi * Real.sqrt (L * Real.log L) := by
  have hL1 : 1 ≤ L := by linarith [Real.log_le_sub_one_of_pos hL]
  have hlog0 : 0 < Real.log L := by linarith
  have hprod1 : 1 ≤ K * (2 * L ^ 2) := by
    nlinarith [sq_nonneg L, mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg L)]
  have hk := sectorExponent_le (cutoff_bounds hL hlog).1
  have ht := log_time_ratio_le hL hlog hK hKupper
  calc
    sectorExponent (4 * L / Real.log L) * Real.log (K * (2 * L ^ 2))
        ≤ (2 * Real.pi * Real.sqrt (4 * L / Real.log L)) * (6 * Real.log L) :=
          mul_le_mul hk ht (Real.log_nonneg hprod1) (by positivity)
    _ = 12 * Real.pi * (Real.sqrt (4 * L / Real.log L) * Real.log L) := by ring
    _ = 24 * Real.pi * Real.sqrt (L * Real.log L) := by rw [sqrt_cutoff_scaling hL hlog0]; ring

noncomputable def lowerConstant : ℝ := 24 * Real.pi + 2

theorem lowerConstant_pos : 0 < lowerConstant := by unfold lowerConstant; positivity

/-- Effective calibration of the final exponent, including the factors
`exp(-1)` and `1/2`; no asymptotic estimate is assumed. -/
theorem parameter_exponential_bound {X K : ℝ} (hX : 2 ≤ X)
    (hloglog : 1 ≤ Real.log (Real.log X)) (hK : 1 ≤ K) (hKupper : K ≤ primeCutoff X) :
    Real.exp (-lowerConstant * Real.sqrt (Real.log X * Real.log (Real.log X))) ≤
      Real.exp (-1 - sectorExponent (primeCutoff X) *
        Real.log (K * (2 * (Real.log X) ^ 2))) / 2 := by
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log X := by
    linarith [Real.log_le_sub_one_of_pos hL]
  have hscale : 1 ≤ Real.sqrt (Real.log X * Real.log (Real.log X)) := by
    have hprod : (1 : ℝ) ≤ Real.log X * Real.log (Real.log X) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (sub_nonneg.mpr hloglog)]
    simpa using Real.sqrt_le_sqrt hprod
  have he := harnack_exponent_le hL hloglog hK hKupper
  change sectorExponent (primeCutoff X) * Real.log (K * (2 * (Real.log X) ^ 2)) ≤ _ at he
  have hexponent : -lowerConstant * Real.sqrt (Real.log X * Real.log (Real.log X)) ≤
      -1 - sectorExponent (primeCutoff X) * Real.log (K * (2 * (Real.log X) ^ 2)) - Real.log 2 := by
    unfold lowerConstant
    nlinarith [log_two_le_one]
  have h := Real.exp_le_exp.mpr hexponent
  rwa [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h

theorem loglog_eventually_large : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (Real.log (X : ℝ)) := by
  exact ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1

/-- The final decay estimate after the local-measure and valuation-rate
construction, with the manuscript's actual cutoff and sector exponent. -/
theorem witness_lower_bound_from_measures {X : ℕ} {a₀ : ℝ} {a M : ℕ → ℝ}
    (hP : IsSquareWitness X a₀ a) (hX : 2 ≤ X)
    (hloglog : 1 ≤ Real.log (Real.log (X : ℝ))) {K : ℝ}
    (hK : 1 ≤ K) (hKupper : K ≤ primeCutoff X)
    (hM : ∀ n ∈ Finset.Icc 1 X, 1 / Real.log (X : ℝ) ≤ M n)
    (hearly : Real.exp (-1) ≤ LowerBound.average (Finset.Icc 1 X) a M a₀ (1 / K))
    (hnonneg : ∀ w ∈ Harnack.sector (sectorExponent (primeCutoff X)),
      0 ≤ (exponentialPolynomial (Finset.Icc 1 X) a M a₀ w).re) :
    Real.exp (-lowerConstant * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ≤ a₀ := by
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log (X : ℝ) := by linarith [Real.log_le_sub_one_of_pos hL]
  have hK0 : 0 < K := by linarith
  have htime : 1 / K ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by
    have hrecip : 1 / K ≤ 1 := (div_le_iff₀ hK0).mpr (by simpa using hK)
    nlinarith [sq_nonneg (Real.log (X : ℝ))]
  have hcut : 0 < primeCutoff (X : ℝ) := by unfold primeCutoff; positivity
  exact (parameter_exponential_bound hXreal hloglog hK hKupper).trans
    (witness_lower_bound_from_sector hP hX hK0 (sectorExponent_ge_one hcut)
      hM hearly htime hnonneg)

end Squares.LowerAnalytic
