import Progressions.Frequency
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The normalized ratio of the shifted zeta factors on one pair
of Fourier variables and its pointwise limit as R grows. -/
open Filter Topology
noncomputable section
namespace Progressions.Selberg

def mainZeta (R : ℝ) (v : ℝ × ℝ) : ℂ :=
  (Real.log R : ℂ) * riemannZeta (1 + (z R v.1 + z R v.2)) /
    (riemannZeta (1 + z R v.1) * riemannZeta (1 + z R v.2))

lemma freq_ne_zero (t : ℝ) : freq t ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

lemma freq_sum_ne_zero (t u : ℝ) : freq t + freq u ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re,freq_re,Complex.zero_re] at he
  norm_num at he

lemma shifted_re {R : ℝ} (hR : 1 < R) (t : ℝ) : 1 < (1 + z R t).re := by
  rw [Complex.add_re,Complex.one_re,z_re]
  exact lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos hR))

lemma zeta_scaled_limit {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun R : ℝ => riemannZeta (1 + w / Real.log R) / (Real.log R : ℂ))
      atTop (𝓝 w⁻¹) := by
  have h₀ : Tendsto (fun R : ℝ => (Real.log R : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have h₁ : Tendsto (fun R : ℝ => 1 + w / (Real.log R : ℂ)) atTop (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [mul_zero,add_zero,div_eq_mul_inv] using
        (tendsto_const_nhds (x:=(1:ℂ))).add (h₀.const_mul w)
    filter_upwards [eventually_gt_atTop 1] with R hR
    exact ne_of_ne_of_eq (add_ne_left.mpr (div_ne_zero hw
      (Complex.ofReal_ne_zero.mpr (Real.log_pos hR).ne'))) rfl
  have h₂ := (riemannZeta_residue_one.comp h₁).const_mul w⁻¹
  rw [mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards with R
  simp only [Function.comp_apply,add_sub_cancel_left]
  rw [← mul_assoc,← mul_div_assoc,inv_mul_cancel₀ hw,one_div,← div_eq_inv_mul]

theorem mainZeta_limit (v : ℝ × ℝ) :
    Tendsto (fun R : ℝ => mainZeta R v) atTop
      (𝓝 (freq v.1 * freq v.2 / (freq v.1 + freq v.2))) := by
  have h₁ := zeta_scaled_limit (freq_ne_zero v.1)
  have h₂ := zeta_scaled_limit (freq_ne_zero v.2)
  have h₃ := zeta_scaled_limit (freq_sum_ne_zero v.1 v.2)
  have he := h₃.div (h₁.mul h₂) (mul_ne_zero
    (inv_ne_zero (freq_ne_zero v.1)) (inv_ne_zero (freq_ne_zero v.2)))
  rw [← mul_inv,inv_div_inv] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with R hR
  have hL := Complex.ofReal_ne_zero.mpr (Real.log_pos hR).ne'
  simp only [Pi.div_apply,mainZeta,z,add_div]
  field_simp

end Progressions.Selberg
