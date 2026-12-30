import TwoSquares.ComplexTail

/-! Proposition 6.3 on the absolute value of the complex transform. -/
noncomputable section
namespace TwoSquares.Paper
open Real Finset Filter Profile Minor

theorem normalized_inequality (u : Profile) {H : ℝ} (hp : 0 < H) (hu : 0 < u.total H)
    (θ : ℝ) :
    ‖paperF u.U H θ‖ ≤ (∑ p ∈ grid H ×ˢ grid H, u.prob H p.1 * u.prob H p.2 *
      ‖seriesC H p θ‖) / Z H := by
  have he : paperB u.U H θ = ∑ p ∈ grid H ×ˢ grid H,
      ((u.sample H p.1 * u.sample H p.2:ℝ):ℂ) * seriesC H p θ := by
    rw [u.paperB_sampling hp, mul_sum]
    exact sum_congr rfl fun p _ => by rw [seriesC_eq hp]; ring
  rw [paperF,he,u.paperB_zero hp,u.B_zero,norm_div, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (sq_pos_of_pos hu) (Z_pos hp)),← div_div]
  apply div_le_div_of_nonneg_right _ (Z_pos hp).le
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (sq_nonneg (u.total H))).trans_eq
  rw [sum_div]
  apply sum_congr rfl
  intro p _
  rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ u.sample H p.1 * u.sample H p.2 from mul_nonneg
    (u.nonneg _) (u.nonneg _)), prob,prob]
  ring

theorem envelope_inequality (u : Profile) {H : ℝ} (hh : 1 ≤ H) (hl : 0 < logWindow H) (hu : 0 < u.total H)
    (θ : ℝ) :
    ‖paperF u.U H θ‖ ≤
      (|envelope (grid H) (dilationGrid H (logWindow H)) (u.prob H) (gauss H) θ| + 3) /
      Z H := by
  have hp : 0 < H := by linarith
  apply (normalized_inequality u hp hu θ).trans
  apply div_le_div_of_nonneg_right _ (Z_pos hp).le
  let V := dilationGrid H (logWindow H)
  let w (p : ℕ × ℕ) := u.prob H p.1 * u.prob H p.2
  have hm : (∑ p ∈ grid H ×ˢ grid H, w p) = 1 := by
    rw [sum_product]
    simp only [w,← sum_mul_sum,u.prob_mass hu,one_mul]
  have hi (p : ℕ × ℕ) :
      w p * ‖seriesC H p θ‖ ≤ w p * (‖wave V (gauss H) (exponent θ p.1 p.2)‖ + 3) := by
    have hw : 0 ≤ w p := mul_nonneg (div_nonneg (u.nonneg _) hu.le) (div_nonneg (u.nonneg _) hu.le)
    apply mul_le_mul_of_nonneg_left _ hw
    have ht := (complex_tail hp hl θ p).trans (logWindow_tail hh)
    exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans ht)
  apply (sum_le_sum (s:=grid H ×ˢ grid H) (fun p _ => hi p)).trans
  simp only [mul_add,sum_add_distrib,← sum_mul,hm,one_mul]
  exact add_le_add (le_abs_self _) le_rfl

theorem proposition_6_3 (u : Profile) {σ ε : ℝ} (hs : 0 < σ) (hs' : σ < 1/4) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ¬ Major H σ θ →
      ‖paperF u.U H θ‖ ≤ B * H ^ (-(1/2 : ℝ) + 2*σ + ε) := by
  let τ := min (ε/4) (1/2)
  have ht : 0 < τ := lt_min (by positivity) (by norm_num)
  have ht' : τ ≤ 1 := (min_le_right _ _).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hτε : τ ≤ ε/4 := min_le_left _ _
  have hk := κ_pos
  refine ⟨14/κ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), envelope_scale u hs hs' ht ht',
    u.total_eventually_pos, logWindow_bounds ht] with H hh hx hu hl
  intro θ rminor
  obtain ⟨r,hq,hq',_,hr⟩ := minor_denominator hh hs rminor
  apply (envelope_inequality u hh hl.1 hu θ).trans
  apply (Minor.finish hs ht hh (hx θ r hq hq' hr)).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh
    (by linarith)) (by positivity)

end TwoSquares.Paper
