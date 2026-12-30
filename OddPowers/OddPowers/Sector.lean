import OddPowers.Laplace

/-! Positivity for the major arcs.

For the choice c = 0 described in the introduction, s < k leaves a positive
angular margin in (2.18). This permits a weaker error estimate than (2.11).
If the one-variable main term dominates the error, the product still has
positive real part. Otherwise we bound the whole product by the sth power
of a constant times the one-variable error. -/

noncomputable section
open Complex
namespace OddPowers

variable {k s : ℕ}

def margin (k s : ℕ) : ℝ := Real.cos ((s:ℝ)/k * (Real.pi/2))

private lemma angle_lt (hsk : s < k) : (s:ℝ)/k * (Real.pi/2) < Real.pi/2 := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_le s).trans_lt hsk
  exact mul_lt_of_lt_one_left (by positivity)
    ((div_lt_one hk).mpr (by exact_mod_cast hsk))

lemma margin_pos (hsk : s < k) : 0 < margin k s :=
  Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_zero.mpr (by positivity))
    (by positivity),angle_lt hsk⟩

lemma model_sector (hs : Even s) (hsk : s < k) {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    margin k s * ‖(a:ℂ)*model k z‖^s ≤ (((a:ℂ)*model k z)^s).re := by
  let w := (s:ℂ) * (log z * ((-(k:ℝ)⁻¹:ℝ):ℂ))
  have hw : |w.im| ≤ (s:ℝ)/k*(Real.pi/2) := by
    have ha := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    have he : w.im = -((s:ℝ)/k)*z.arg := by
      simp only [w,mul_im,natCast_re,natCast_im,ofReal_im,ofReal_re,log_im]
      ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ (s:ℝ)/k by positivity)]
    exact mul_le_mul_of_nonneg_left ha.le (by positivity)
  have hc : margin k s ≤ Real.cos w.im := by
    rw [← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (le_trans (angle_lt hsk).le (by linarith [Real.pi_pos])) hw
  have h0 : z ≠ 0 := by rintro rfl; exact (lt_irrefl _ hz)
  have hk := (Nat.zero_le s).trans_lt hsk
  have he : ((a:ℂ)*model k z)^s = cexp w * (((a * gain k)^s:ℝ):ℂ) := by
    rw [model_eval hk hz,cpow_def_of_ne_zero h0,ofReal_pow,ofReal_mul]
    unfold w
    rw [exp_nat_mul,mul_pow,mul_pow,mul_pow]
    ring
  rw [← norm_pow,he,norm_mul,norm_exp,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hs.pow_nonneg _),mul_re (cexp w),ofReal_im,mul_zero,sub_zero,ofReal_re,exp_re,
    ← mul_assoc,mul_comm (margin k s)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
    (hs.pow_nonneg _)

theorem sector_bound {c : ℝ} (hc : 0 < c) (s : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : ℂ, ∀ B : ℝ, ‖x-y‖ ≤ B →
      c * ‖y‖^s ≤ (y^s).re → -(C * B^s) ≤ (x^s).re := by
  have h : ContinuousAt (fun t : ℂ => t^s) 1 := by fun_prop
  obtain ⟨d,hd,ht⟩ := Metric.continuousAt_iff.mp h c hc
  refine ⟨(1+d⁻¹)^s,one_le_pow₀ (by simp [hd.le]),?_⟩
  intro x y B hxy hy
  have hB := (norm_nonneg _).trans hxy
  by_cases h : ‖y‖ ≤ d⁻¹ * B
  · have hx : ‖x‖ ≤ (1+d⁻¹)*B := calc
      ‖x‖ ≤ ‖x-y‖ + ‖y‖ := norm_le_norm_sub_add _ _
      _ ≤ B + d⁻¹*B := add_le_add hxy h
      _ = _ := by ring
    rw [← mul_pow]
    refine neg_le.mpr ((le_abs_self _).trans ?_)
    rw [abs_neg]
    exact (abs_re_le_norm _).trans (by rw [norm_pow]; gcongr)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) (not_le.mp h))
  have ht' : dist (x/y) 1 < d := by
    rw [dist_eq_norm,div_sub_one hy0,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hy0)]
    exact hxy.trans_lt ((inv_mul_lt_iff₀ hd).mp (not_le.mp h))
  have he := ht ht'
  rw [dist_eq_norm,one_pow,div_pow,div_sub_one (pow_ne_zero _ hy0),norm_div,
    div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ hy0)),norm_pow] at he
  have hr := (neg_le_abs (x^s-y^s).re).trans ((abs_re_le_norm _).trans he.le)
  rw [sub_re] at hr
  exact (neg_nonpos.mpr (by positivity)).trans (by linarith)

end OddPowers
