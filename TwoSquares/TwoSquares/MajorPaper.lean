import TwoSquares.Normalization

/-! Section 5. Normalize the zero frequency by the full lattice sum. -/
noncomputable section
namespace TwoSquares.Paper
open Real Filter Local
open scoped ContDiff

theorem step_eq {H : ℝ} (q : ℕ) (β : ℝ) :
    step q H (β*H^4) = q * (1 + |β| * H^4) / H := by
  rw [step, abs_mul,abs_of_nonneg (by positivity : 0 ≤ H^4)]
  ring

theorem raw_major {u : Profile} (hu : ContDiff ℝ ∞ u.U) {J : ℕ} (hj : 1 ≤ J) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ∀ r : ℚ, (r.den:ℝ) ≤ H →
      let t := (θ-r)*H^4
      step r.den H t ≤ 2 →
      ‖paperB u.U H θ - Local.C r.den (numerator r) * u.W t * paperB u.U H 0‖ ≤
        D * H^3 * step r.den H t^J := by
  obtain ⟨D,hD,h⟩ := unnormalized_poisson hu hj
  obtain ⟨_,D₀,hD₀,h₀⟩ := lemma_3_1 hu J (by exact_mod_cast (show 0 < J from hj))
  refine ⟨D*2^J + D₀, by positivity, ?_⟩
  filter_upwards [h,h₀,eventually_ge_atTop (1:ℝ)] with H he he₀ hh
  intro θ r hr t ht
  have hp : 0 < H := by linarith
  have hd : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.pos
  let s := step r.den H t
  have hs := step_nonneg hp r.den t
  have h1 : H⁻¹ ≤ s := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right hd hp.le).trans (le_mul_of_one_le_right
      (by positivity) (le_add_of_nonneg_right (abs_nonneg _)))
  have h2 : ‖C r.den (numerator r) * u.W t‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (W_norm u t)).trans (C_norm r)
  have hb : ‖leading u H t r - C r.den (numerator r) * u.W t * paperB u.U H 0‖ ≤
      D₀ * H^3 * s^J := by
    rw [leading_eq,← mul_sub,norm_mul, norm_sub_rev]
    apply (mul_le_of_le_one_left (norm_nonneg _) h2).trans
    apply he₀.trans
    rw [Real.rpow_neg hp.le,Real.rpow_natCast,← inv_pow]
    exact mul_le_mul (le_mul_of_one_le_right hD₀.le (one_le_pow₀ hh))
      (pow_le_pow_left₀ (by positivity) h1 _) (by positivity) (by positivity)
  have ha : s^(2*J) ≤ 2^J * s^J := by
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs ht _) (pow_nonneg hs _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (leading u H t r) _).trans
  apply (add_le_add ((he θ r hr).trans
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ D*H^3))) hb).trans_eq
  unfold s
  ring

theorem lemma_5_1 {u : Profile} (hu : ContDiff ℝ ∞ u.U) {σ : ℝ} (hs : 0 < σ)
    {J : ℕ} (hj : 1 ≤ J) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ∀ r : ℚ,
      (r.den:ℝ) ≤ Q H σ → Close H σ θ r →
      ‖paperB u.U H θ - Local.C r.den (numerator r) * u.W ((θ-r)*H^4) * paperB u.U H 0‖ ≤
        A * u.B H 0 * (r.den * (1 + |θ-r| * H^4) / H)^J := by
  obtain ⟨D,hD,h⟩ := raw_major hu hj
  have hc := half_pos (CU_pos u)
  refine ⟨D / (CU u / 2), by positivity, ?_⟩
  filter_upwards [h,B_lower hu,eventually_ge_atTop (1:ℝ)] with H he hl hh
  intro θ r hd hclose
  have hq : Q H σ ≤ H := by
    rw [Q]
    exact (Real.rpow_le_rpow_of_exponent_le hh (show 1-4*σ ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  have hb := (major_size hh hd hclose).trans (mul_le_of_le_one_right (by norm_num)
    (Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith)))
  have ht := he θ r (hd.trans hq)
  dsimp only at ht
  rw [step_eq] at ht
  apply (ht hb).trans
  have hp : 0 < H := by linarith
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ = D / (CU u / 2) * (CU u / 2 * H^3) := by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_pos hD hc).le

theorem major_estimate {u : Profile} (hu : ContDiff ℝ ∞ u.U) : u.MajorEstimate := by
  intro σ hs _ J hj
  obtain ⟨A,hA,he⟩ := lemma_5_1 hu hs hj
  refine ⟨A,hA,?_⟩
  filter_upwards [he,u.B_eventually_pos,eventually_gt_atTop (0:ℝ)] with H h hb hp
  intro θ r hr hc
  let z := C r.den (numerator r) * u.W ((θ-r)*H^4)
  have h₁ := (Complex.abs_re_le_norm _).trans (h θ r hr hc)
  rw [Complex.sub_re,u.paperB_re hp,u.paperB_zero hp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h₁
  change |u.B H θ / u.B H 0 - z.re| ≤ _
  rw [div_sub' hb.ne',abs_div,abs_of_pos hb,div_le_iff₀ hb]
  unfold z
  convert! h₁ using 1 <;> ring

end TwoSquares.Paper
