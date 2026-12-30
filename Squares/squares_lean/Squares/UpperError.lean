import Squares.UpperConstruction
import Squares.UpperParameters
import Squares.UpperAsymptotic

/-! # Eventual error bounds for the actual Gaussian construction

This specializes the polynomial error estimates to the manuscript's height
`sqrt N / log N` and integer dilation cutoff `floor (H^(1/8))`.
-/

noncomputable section
open Filter
open scoped Topology

namespace Squares.UpperError

open UpperConstruction UpperAsymptotic

/-- The actual integer cutoff used for the dilations. -/
def dilationCutoff (H : ℝ) : ℕ := ⌊H ^ (1 / 8 : ℝ)⌋₊

/-- A fixed absolute constant absorbing the Poisson and cutoff errors. -/
def errorConstant : ℝ := poissonConstant + 2 + Real.sqrt (2 * Real.pi)

lemma errorConstant_pos : 0 < errorConstant := by
  unfold errorConstant poissonConstant
  positivity

/-- An explicit bound before the height is specialized. -/
theorem analyticError_le_power {H N : ℝ} (hH : 1 ≤ H)
    (htail : Real.exp (-N / (2 * H^2)) * H ^ (5 / 4 : ℝ) ≤ 1) :
    analyticError (dilationCutoff H) H N ≤ errorConstant * H ^ (3 / 4 : ℝ) := by
  have hC : 0 ≤ poissonConstant := Real.sqrt_nonneg _
  simpa only [analyticError, cutoffError, dilationCutoff, errorConstant, add_assoc] using
    UpperParameters.analytic_error_le_power hC hH (Real.exp_pos _).le htail

/-- The Gaussian tail makes the actual analytic error at most `K H^(3/4)`. -/
theorem analyticError_le_power_eventually : ∀ᶠ N : ℕ in atTop,
    analyticError (dilationCutoff (height N)) (height N) N ≤
      errorConstant * height N ^ (3 / 4 : ℝ) := by
  have hheight : Tendsto (fun N : ℕ => height N) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hheight.eventually_ge_atTop 1,
    height_pow_tail_eventually (5 / 4) (by norm_num)] with N hH htail
  apply analyticError_le_power hH
  simpa only [mul_comm] using htail

/-- Dividing the actual error by the main height leaves a negative quarter power. -/
theorem analyticError_div_height_le_power_eventually : ∀ᶠ N : ℕ in atTop,
    analyticError (dilationCutoff (height N)) (height N) N / height N ≤
      errorConstant * height N ^ (-(1 / 4) : ℝ) := by
  have hheight : Tendsto (fun N : ℕ => height N) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [analyticError_le_power_eventually, hheight.eventually_gt_atTop 0] with N herr hH
  have heq : height N ^ (3 / 4 : ℝ) / height N = height N ^ (-(1 / 4) : ℝ) := by
    calc
      _ = height N ^ (3 / 4 : ℝ) / height N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = height N ^ ((3 / 4 : ℝ) - 1) := (Real.rpow_sub hH _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ (errorConstant * height N ^ (3 / 4 : ℝ)) / height N :=
      div_le_div_of_nonneg_right herr hH.le
    _ = _ := by rw [mul_div_assoc, heq]

/-- Every fixed slow exponential rate eventually dominates the normalized analytic error. -/
theorem analyticError_div_height_le_eventually {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop,
      analyticError (dilationCutoff (height N)) (height N) N / height N ≤
        Real.exp (-d * scale (height N)) := by
  have hheight : Tendsto (fun N : ℕ => height N) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [analyticError_div_height_le_power_eventually,
    hheight.eventually (UpperParameters.eventually_constant_negative_power_error
      errorConstant hd (by norm_num : (0 : ℝ) < 1 / 4))] with N herr hsmall
  exact herr.trans (by simpa only [scale] using hsmall)

/-- An equivalent form which keeps the main height outside the error rate. -/
theorem analyticError_le_eventually {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop,
      analyticError (dilationCutoff (height N)) (height N) N ≤
        height N * Real.exp (-d * scale (height N)) := by
  have hheight : Tendsto (fun N : ℕ => height N) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [analyticError_div_height_le_eventually hd,
    hheight.eventually_gt_atTop 0] with N herr hH
  simpa only [mul_comm] using (div_le_iff₀ hH).mp herr

/-- Any fixed nonnegative prefactor can be absorbed without changing a prescribed rate. -/
theorem scaled_analyticError_div_height_le_eventually {C d : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop,
      C * (analyticError (dilationCutoff (height N)) (height N) N / height N) ≤
        Real.exp (-d * scale (height N)) := by
  have hheight : Tendsto (fun N : ℕ => height N) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [analyticError_div_height_le_power_eventually,
    hheight.eventually (UpperParameters.eventually_constant_negative_power_error
      (C * errorConstant) hd (by norm_num : (0 : ℝ) < 1 / 4))] with N herr hsmall
  exact (mul_le_mul_of_nonneg_left herr hC).trans (by simpa only [mul_assoc, scale] using hsmall)

/-- The analytic error eventually leaves at least half the Gaussian main term. -/
theorem analyticError_le_half_main_eventually : ∀ᶠ N : ℕ in atTop,
    analyticError (dilationCutoff (height N)) (height N) N ≤
      Real.sqrt Real.pi * height N / 2 := by
  have hheight : Tendsto (fun N : ℕ => height N) atTop atTop :=
    height_tendsto.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun N : ℕ => errorConstant * height N ^ (-(1 / 4) : ℝ))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hheight
    simpa using h.const_mul errorConstant
  have hpi : 0 < Real.sqrt Real.pi / 2 := by positivity
  filter_upwards [analyticError_div_height_le_power_eventually,
    hsmall.eventually_lt_const hpi, hheight.eventually_gt_atTop 0] with N herr hsmall hH
  have h := (div_le_iff₀ hH).mp (herr.trans hsmall.le)
  nlinarith only [h]

/-- The exact prefactor appearing in the normalized square witness. -/
theorem witness_error_le_eventually {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop,
      (2 / Real.sqrt Real.pi) *
        (analyticError (dilationCutoff (height N)) (height N) N / height N) ≤
          Real.exp (-d * scale (height N)) :=
  scaled_analyticError_div_height_le_eventually (by positivity) hd

end Squares.UpperError
