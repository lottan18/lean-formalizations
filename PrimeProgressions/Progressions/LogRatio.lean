import Progressions.Scales

open Filter Real
namespace Progressions.Lattice

theorem size_log_ratio (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^d ≤ (5 / 4 : ℝ) * (Real.log (size (1/10) X))^d := by
  let η := (1/5:ℝ) / ((d:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hηd : ((d:ℝ)+1)*η = 1/5 := mul_div_cancel₀ _ (by positivity)
  have hη' : η ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg d) hη.le]
  have hpow : (4/5:ℝ) ≤ (1-η)^d := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -η) d)
    linarith
  have ha : (0:ℝ) < 1/10 := by norm_num
  have ha' : (1:ℝ)/10 ≤ 1 := by norm_num
  filter_upwards [modulus_bound ha ha',log_small 4 hη (by norm_num : (0:ℝ)<1/2),
    (size_large ha ha').eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with X hw hx hn hX
  let W := modulus (1/10) X
  let N := size (1/10) X
  have hw' : 0 < W := primorial_pos _
  have hn' : 0 < N := hn
  have hu : X < (N+1)*W := (Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self _)
  have hsize : X ≤ N*(2*W) := by
    rw [← mul_assoc]
    exact hu.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hsmall : 2*(W:ℝ) ≤ (X:ℝ)^η := by
    change (W:ℝ) ≤ _ at hw
    linarith
  have hbound : (X:ℝ) ≤ N*(X:ℝ)^η :=
    le_trans (by exact_mod_cast hsize : (X:ℝ) ≤ (N:ℝ)*(2*(W:ℝ)))
      (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg N))
  have hlog := log_le_log (by positivity) hbound
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity)] at hlog
  have hl : (1-η)*log X ≤ log N := by linarith
  have hp := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hη') (log_natCast_nonneg X)) hl d
  rw [mul_pow] at hp
  have ht := (mul_le_mul_of_nonneg_right hpow (pow_nonneg (log_natCast_nonneg X) d)).trans hp
  change log X ^ d ≤ (5/4:ℝ) * log N ^ d
  linarith

end Progressions.Lattice
