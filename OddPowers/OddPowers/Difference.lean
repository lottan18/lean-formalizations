import OddPowers.Laplace

/-! An elementary form of the major arc estimate needed in place of the
general approximation from Vaughan's Theorem 4.1. We use a smooth average
of first differences on each residue class. Its inverse has bounded
variation when the change in the phase over a period is small. -/

noncomputable section
open Complex MeasureTheory
namespace OddPowers

variable {z : ℂ} {a b : ℝ}

def pulse (z : ℂ) (t : ℝ) := cexp (-z*(t:ℂ))

@[fun_prop] lemma pulse_cont (z : ℂ) : Continuous (pulse z) := by unfold pulse; fun_prop

lemma pulse_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (pulse z) (pulse z t * -z) t := by
  simpa only [pulse,ofReal_one,mul_one] using!
    (((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp)

lemma pulse_le (hz : 0 < z.re) (ha : 0 ≤ a) : ‖pulse z a‖ ≤ 1 := by
  rw [pulse,norm_exp,mul_re]
  simp only [ofReal_im,ofReal_re,mul_zero,sub_zero,neg_re]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha)

lemma pulse_diff (hz : 0 < z.re) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖pulse z b - pulse z a‖ ≤ ‖z‖ * (b-a) := by
  have hr (t : ℝ) (_ : t ∈ Set.Ici (0:ℝ)) := (pulse_deriv z t).hasDerivWithinAt
    (s:=Set.Ici (0:ℝ))
  have h (t : ℝ) (ht : t ∈ Set.Ici (0:ℝ)) : ‖pulse z t * -z‖ ≤ ‖z‖ := by
    rw [norm_mul,norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (pulse_le hz ht)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using
    (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hr h
      (show a ∈ Set.Ici (0:ℝ) from ha) (show b ∈ Set.Ici (0:ℝ) from ha.trans hab)

def average (z : ℂ) (d : ℝ) := ∫ y in (0:ℝ)..1, pulse z (d*y)

lemma average_eq (z : ℂ) (d : ℝ) : average z d * (-z*d) = pulse z d - 1 := by
  have he (t : ℝ) : pulse z (d*t) = pulse (z*d) t := by
    simp [pulse,mul_assoc]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun x _ => pulse_deriv (z*d) x)
    (((pulse_cont _).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at h
  simp only [average,he,neg_mul]
  simpa only [pulse,ofReal_one,ofReal_zero,mul_one,mul_zero,neg_mul,exp_zero] using h

lemma average_diff (hz : 0 < z.re) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖average z b - average z a‖ ≤ ‖z‖ * (b-a) := by
  rw [average,average,← intervalIntegral.integral_sub
    ((show Continuous (fun t => pulse z (b*t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t => pulse z (a*t)) by fun_prop).intervalIntegrable _ _)]
  suffices h : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖pulse z (b*t)-pulse z (a*t)‖ ≤ ‖z‖ * (b-a) by
    simpa only [sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const h
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht' : 0 ≤ t := ht.1.le
  apply (pulse_diff hz (show 0 ≤ a*t by positivity)
    (mul_le_mul_of_nonneg_right hab ht')).trans
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sub_nonneg.mpr hab) ht.2)
    (norm_nonneg _)

lemma average_lower (hz : 0 < z.re) (ha : 0 ≤ a) (h : ‖z‖ * a ≤ 1/8) :
    1/2 ≤ ‖average z a‖ := by
  have hd := average_diff hz le_rfl ha
  have he : average z 0 = 1 := by simp [average,pulse]
  rw [he,sub_zero,norm_sub_rev] at hd
  have hh := (norm_sub_norm_le _ _).trans hd
  rw [norm_one] at hh
  linarith

lemma average_inv (hz : 0 < z.re) (ha : 0 ≤ a) (h : ‖z‖ * a ≤ 1/8) :
    ‖(average z a)⁻¹‖ ≤ 2 := by
  have hb := average_lower hz ha h
  rw [norm_inv,inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

lemma average_inv_diff (hz : 0 < z.re) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ‖z‖ * b ≤ 1/8) :
    ‖(average z a)⁻¹ - (average z b)⁻¹‖ ≤ 4*(‖z‖ * b - ‖z‖ * a) := by
  have ha' := average_lower hz ha ((mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans h)
  have hb' := average_lower hz (ha.trans hab) h
  have ha0 : 0 < ‖average z a‖ := by linarith
  have hb0 : 0 < ‖average z b‖ := by linarith
  rw [inv_sub_inv (norm_pos_iff.mp ha0) (norm_pos_iff.mp hb0),norm_div,norm_mul,
    div_le_iff₀ (by positivity),← mul_sub]
  apply (average_diff hz ha hab).trans
  have hl : 1/2*(1/2) ≤ ‖average z a‖*‖average z b‖ := by gcongr
  have hnon : 0 ≤ ‖z‖*(b-a) := mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hab)
  nlinarith [mul_le_mul_of_nonneg_left hl hnon]

end OddPowers
