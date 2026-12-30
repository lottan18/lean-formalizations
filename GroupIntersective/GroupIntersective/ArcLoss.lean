import GroupIntersective.Major

/-! Uniform smallness of the sieve error in §10. Throughout, U =
exp(√log X), and F is a strictly smaller power of log X. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

theorem cutoff_square {X : ℝ} (hx : 1 < X) :
    log (sieveCutoff X)*log (sieveCutoff X) = log X := by
  rw [sieveCutoff,log_exp,← Real.rpow_add (log_pos hx),add_halves,Real.rpow_one]

theorem F_small {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, A*F ε X ≤ c * log (sieveCutoff X) := by
  obtain ⟨n,hn⟩ := exists_nat_gt A
  filter_upwards [eventually_gt_atTop 1,weylCutoff_small he hc one_pos n] with X hx h
  have hX : 0 < X := by linarith
  have hl := log_pos hx
  have hu : 0 < log (sieveCutoff X) := by rw [sieveCutoff,log_exp]; positivity
  have hf : 0 < F ε X := by unfold F; positivity
  have hz : 0 < weylCutoff ε X := exp_pos _
  rw [one_mul] at h
  have ht := log_le_log (pow_pos hz n) h
  rw [log_pow,weylCutoff,log_exp,modulusExponent_eq he,Real.rpow_add hl,log_rpow hX] at ht
  apply (mul_le_mul_of_nonneg_right hn.le hf.le).trans
  apply le_of_mul_le_mul_right _ hu
  rw [mul_assoc c,cutoff_square hx,mul_assoc,mul_comm (F ε X),sieveCutoff,log_exp]
  exact ht

theorem F_large {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ F ε X ∧ log (log X) ≤ F ε X := by
  have hh := (exponent_bounds he).1
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (Subpower.log (exponent ε) hh)] with X hx ht
  exact ⟨one_le_rpow hx hh.le,ht.2⟩

theorem sieve_length {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, 2*sieveC*log (sieveCutoff X)*log (log (sieveCutoff X)) ≤ c * log X := by
  filter_upwards [eventually_gt_atTop 1,F_small (by norm_num : (0:ℝ)<1) hc (2*sieveC),
      F_large (by norm_num : (0:ℝ)<1),tendsto_log_atTop.eventually_ge_atTop 1] with X hx hs hl hlog
  let U := sieveCutoff X
  have hu : 0 < log U := by unfold U; rw [sieveCutoff,log_exp]; positivity
  have h : log (log U) ≤ F 1 X := by
    apply le_trans _ hl.2
    apply log_le_log hu
    unfold U
    rw [sieveCutoff,log_exp]
    exact rpow_le_self_of_one_le hlog (by norm_num)
  rw [mul_right_comm (2*sieveC),← cutoff_square hx,← mul_assoc c (log (sieveCutoff X))]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h (by have := sieveC_pos; positivity : 0 ≤ 2*sieveC)).trans hs)
    hu.le

theorem sieve_error_small {c ε C : ℝ} (hc : 0 < c) (he : 0 < ε) (hC : 0 < C) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, c * log X ≤ log Y →
      C*(log X)^n * exp (-(1/8) * log Y / log (sieveCutoff X)) ≤ exp (-F ε X) := by
  filter_upwards [eventually_gt_atTop 1,F_large he,
    F_small he (show 0 < c/8 by positivity) (|log C|+n+1)]
    with X hx hf hsmall
  intro Y hY
  let U := sieveCutoff X
  have hl := log_pos hx
  have hu : 0 < log U := by unfold U; rw [sieveCutoff,log_exp]; positivity
  have hneg : -(1/8) * log Y / log U ≤ -(c/8)*log U := by
    rw [div_le_iff₀ hu,mul_assoc]
    change -(1/8)*log Y ≤ -(c/8)*(log (sieveCutoff X)*log (sieveCutoff X))
    rw [cutoff_square hx]
    linarith
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hC.ne' (by positivity),log_pow,log_exp,log_exp]
  have h0 : log C ≤ |log C| *F ε X := (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) hf.1)
  unfold U at hneg
  linarith [mul_le_mul_of_nonneg_left hf.2 (Nat.cast_nonneg (α:=ℝ) n)]

theorem sharp_small {ε A C : ℝ} (he : 0 < ε) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ α : ℝ, exp (-F ε X) ≤ α →
      C * α^(-A) ≤ sieveCutoff X := by
  filter_upwards [F_large he,F_small he one_pos (|log C|+A)] with X hf hs
  intro α hα
  have ha := (exp_pos _).trans_le hα
  have hu : 0 < sieveCutoff X := exp_pos _
  have h := log_le_log (exp_pos _) hα
  rw [log_exp] at h
  rw [← log_le_log_iff (by positivity) hu,log_mul hC.ne' (by positivity),log_rpow ha]
  have h0 : log C ≤ |log C| *F ε X := (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) hf.1)
  linarith [mul_le_mul_of_nonneg_left h hA.le]

end GroupIntersective
