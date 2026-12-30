import Progressions.EulerZeta
import Progressions.BadPrimeZeta

/-! An integrable majorant after multiplying by the two Schwartz weights.
Near the pole use its residue. Outside that disk both powers of log R
in the crude reciprocal estimate are absorbed by the frequency. -/
open Filter Topology
noncomputable section
namespace Progressions.Selberg

lemma near_reciprocal :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 < s.re → ‖s-1‖ < δ →
      ‖(riemannZeta s)⁻¹‖ ≤ 2 * ‖s-1‖ := by
  have he : ∀ᶠ s in 𝓝[≠] (1:ℂ), 1/2 < ‖(s-1) * riemannZeta s‖ :=
    riemannZeta_residue_one.norm.eventually_const_lt (by norm_num)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨δ,hδ,?_⟩
  intro s hs hd
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  have hh' := hh ((dist_eq_norm s 1).trans_lt hd) hs'
  rw [norm_mul] at hh'
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs))]
  nlinarith

lemma freq_bound (t : ℝ) : ‖freq t‖ ≤ (1+2*Real.pi)*(1+‖t‖) := by
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_one,Complex.norm_I,Complex.norm_real,Complex.norm_of_nonneg
    Real.pi_pos.le,mul_one]
  norm_num
  nlinarith [Real.pi_pos,abs_nonneg t]

lemma scaled_inverse_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 < R → 1 ≤ Real.log R → ∀ t : ℝ,
      Real.log R * ‖(riemannZeta (1 + z R t))⁻¹‖ ≤ C * (1+‖t‖)^2 := by
  obtain ⟨δ,hδ,hd⟩ := near_reciprocal
  let A := 1 + 2 * Real.pi
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max (2*A) (2*(A/δ)^2),by positivity,?_⟩
  intro R hr hL t
  have hl := Real.log_pos hr
  have hz : ‖1 + z R t - 1‖ = ‖freq t‖ / Real.log R := by
    rw [add_sub_cancel_left,z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  have hb : ‖freq t‖ ≤ A * (1+‖t‖) := freq_bound t
  by_cases h : ‖1 + z R t - 1‖ < δ
  · refine (mul_le_mul_of_nonneg_left (hd _ (shifted_re hr t) h) hl.le).trans ?_
    rw [hz,mul_left_comm,mul_div_cancel₀ _ hl.ne']
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    nlinarith [mul_nonneg hA.le (norm_nonneg t),mul_nonneg hA.le (sq_nonneg ‖t‖)]
  rw [hz,not_lt,le_div_iff₀ hl] at h
  have ht : Real.log R ≤ A/δ * (1+‖t‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_comm]
    exact h.trans hb
  have hinv := (zeta_bound (shifted_re hr t)).2
  rw [Complex.add_re,Complex.one_re,add_sub_cancel_left,z_re,one_div,one_div,inv_inv] at hinv
  refine (mul_le_mul_of_nonneg_left hinv hl.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [mul_assoc,← mul_pow]
  exact le_trans (by nlinarith : Real.log R * (1 + Real.log R) ≤ 2 * (Real.log R)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le ht 2) (by norm_num))


lemma scaled_sum_bound {R : ℝ} (hr : 1 < R) (hL : 1 ≤ Real.log R) (v : ℝ × ℝ) :
    ‖riemannZeta (1 + (z R v.1 + z R v.2))‖ / Real.log R ≤ 2 := by
  have hl := Real.log_pos hr
  have hs : 1 < (1 + (z R v.1 + z R v.2)).re := by
    simp only [Complex.add_re,Complex.one_re,z_re]
    exact lt_add_of_pos_right _ (by positivity)
  have h := (zeta_bound hs).1
  rw [Complex.add_re,Complex.one_re,add_sub_cancel_left,Complex.add_re,z_re,z_re,
      ← add_div,one_div ((1+1)/Real.log R),inv_div] at h
  rw [div_le_iff₀ hl]
  linarith

theorem mainZeta_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℝ in atTop, ∀ v : ℝ × ℝ,
      ‖mainZeta R v‖ ≤ A * (1+‖v.1‖)^2 * (1+‖v.2‖)^2 := by
  obtain ⟨C,hC,h⟩ := scaled_inverse_bound
  refine ⟨2*C*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with R hr hL
  intro v
  have hl := Real.log_pos hr
  have ht := mul_le_mul (mul_le_mul (scaled_sum_bound hr hL v) (h hr hL v.1)
    (by positivity) (by positivity)) (h hr hL v.2) (by positivity) (by positivity)
  rw [mainZeta,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  simp only [norm_inv] at ht
  convert ht using 1 <;> first | rfl | ring1 | field_simp

end Progressions.Selberg
