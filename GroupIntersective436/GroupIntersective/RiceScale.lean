import GroupIntersective.Subpower

/-! # Sieve level on the scales of Section 8
Take D = Z², U = exp(√log X), and s = log D / log(2U).
Then exp(−s) ≤ exp(−F), and D² costs an arbitrarily small power of X. -/
noncomputable section
namespace GroupIntersective.Rice
open Real Polynomial Filter

theorem scales {ε X : ℝ} (he : 0 < ε) (hlog : 1 ≤ log X) :
    let Z := weylCutoff ε X
    let U := sieveCutoff X
    ∃ s : ℝ, 1 ≤ s ∧ 1 ≤ Z^2 ∧ 2*U = (Z^2)^(1/s) ∧ exp (-s) ≤ exp (-F ε X) := by
  intro Z U
  have hu : 2 ≤ U := (cutoff_bounds hlog 1).1
  have hz : 2 ≤ Z := cutoff_ge he hlog
  have hu' : 0 < U := by linarith
  have hz' : 0 < Z := by linarith
  have hlu := log_pos (show 1 < U by linarith)
  have hl2 := log_pos (show 1 < 2*U by linarith)
  have hlz := log_pos (show 1 < Z by linarith)
  have hF : 1 ≤ F ε X := one_le_rpow hlog (exponent_bounds he).1.le
  have hr : log Z / log U = F ε X := by
    have hr := cutoff_ratio hlog he
    rw [neg_div,neg_inj] at hr
    exact hr
  let s := (2*log Z) / log (2*U)
  have hs : F ε X ≤ s := by
    rw [← hr]
    apply (div_le_div_iff₀ hlu hl2).mpr
    rw [log_mul (by norm_num) hu'.ne']
    nlinarith [mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 2) hu) hlz.le]
  refine ⟨s,hF.trans hs,one_le_pow₀ (by linarith),?_,exp_le_exp.mpr (neg_le_neg hs)⟩
  rw [Real.rpow_def_of_pos (by positivity : 0 < Z^2),log_pow,Nat.cast_ofNat]
  have ht : 2*log Z*(1/s) = log (2*U) := by unfold s; field_simp
  rw [ht,exp_log (by positivity)]

theorem scale_cost {ε X ρ N B : ℝ} (he : 0 < ε) (hlog : 1 ≤ log X) (hx : 1 < X)
    (hN : 0 < N) (h : B * (weylCutoff ε X)^5 ≤ X^ρ) :
    B * ((weylCutoff ε X)^2)^2 * (N/X^ρ) ≤ exp (-F ε X)*N := by
  let Z := weylCutoff ε X
  have hz : 0 < Z := exp_pos _
  have ht : 1 ≤ exp (-F ε X) * Z := by
    unfold Z weylCutoff F
    rw [← exp_add,one_le_exp_iff,modulusExponent_eq he,neg_add_eq_sub]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hlog (by linarith))
  have hx0 : 0 < X := by linarith
  apply (mul_le_mul_iff_of_pos_right hz).mp
  calc
    _ = B * Z^5 / X^ρ * N := by unfold Z; ring
    _ ≤ N := mul_le_of_le_one_left hN.le ((div_le_one (by positivity)).mpr h)
    _ ≤ exp (-F ε X) * N * Z := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left hN.le ht

end GroupIntersective.Rice
