import GroupIntersective.ArcSize

/-! Inversion of the two estimates of Lemma 9.1 in §10. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

def arcRadius (C α X : ℝ) := C*(loss α)^2/X
def arcLimit (n : ℕ) (ε C α : ℝ) := C^((n:ℝ)+ε)*α^(-((n:ℝ)+ε))
def widthConstant (C : ℝ) := 2*(1+|log C| / log (3/2))^2

theorem qDecay_le {n q : ℕ} {ε : ℝ} (he : 0 < ε) (hq : 0 < q) :
    qDecay n ε q ≤ 1 := by
  unfold qDecay
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hq) (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem invert_arc {n q : ℕ} {θ C X α ε : ℝ} (he : 0 < ε) (hq : 0 < q)
    (hx : 0 < X) (hc : 0 < C) (ha : 0 < α) (ha' : α ≤ 2/3)
    (h : α ≤ C*(bumpDecay θ X*qDecay n ε q)) :
    |θ| ≤ arcRadius (widthConstant C) α X ∧ (q:ℝ) ≤ arcLimit n ε C α := by
  let r := Real.sqrt (|θ| *X/2)
  let t := (n:ℝ)+ε
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ht : 0 < t := by unfold t; positivity
  have hq0 : 0 < (q:ℝ) := by positivity
  have hb : 0 < bumpDecay θ X := exp_pos _
  have hb' : bumpDecay θ X ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hq' : 0 < qDecay n ε q := by unfold qDecay; positivity
  constructor
  · have h1 : α ≤ C*exp (-r) := h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hb.le (qDecay_le he hq)) hc.le)
    have hL : log (3/2) ≤ loss α := log_le_log (by norm_num)
      ((le_div_iff₀ ha).mpr (by linarith))
    have hl : 0 < log (3/2) := log_pos (by norm_num)
    have hrb : r ≤ (1+|log C| /log (3/2))*loss α := by
      have hh := log_le_log ha h1
      rw [log_mul hc.ne' (by positivity),log_exp] at hh
      have hc' : log C ≤ |log C| /log (3/2)*loss α := by
        refine (le_abs_self _).trans ?_
        rw [div_mul_eq_mul_div,le_div_iff₀ hl]
        exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      have he : loss α = -log α := by rw [loss,one_div,log_inv]
      rw [add_mul,one_mul]
      linarith
    have hsq := pow_le_pow_left₀ hr hrb 2
    rw [mul_pow,show r^2 = |θ| *X/2 by exact Real.sq_sqrt (by positivity)] at hsq
    rw [arcRadius,widthConstant,le_div_iff₀ hx]
    linarith
  · have h2 : α ≤ C*qDecay n ε q := h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hq'.le hb') hc.le)
    have hle : (q:ℝ)^t⁻¹ ≤ C/α := by
      rw [qDecay,neg_div,one_div,Real.rpow_neg hq0.le,← div_eq_mul_inv] at h2
      rw [le_div_iff₀ ha,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp h2
    have hu := Real.rpow_le_rpow (by positivity) hle ht.le
    rw [← Real.rpow_mul hq0.le,inv_mul_cancel₀ ht.ne',Real.rpow_one,Real.div_rpow hc.le ha.le] at hu
    rw [arcLimit,Real.rpow_neg ha.le,← div_eq_mul_inv]
    exact hu

theorem envelope_of_major {n q : ℕ} {θ C X α ε A J Y : ℝ}
    (hx : 0 < X) (hlarge : α/512 * X ≤ A)
    (herror : 1024*C*J*majorError (sieveCutoff X) Y q ≤ α)
    (h : A ≤ C*(X*bumpDecay θ X*qDecay n ε q + J*X*majorError (sieveCutoff X) Y q)) :
    α ≤ (1024*C)*(bumpDecay θ X*qDecay n ε q) := by
  apply le_of_mul_le_mul_right _ hx
  linarith [mul_le_mul_of_nonneg_right herror hx.le]

theorem majorError_small {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    {ε C : ℝ} (he : 0 < ε) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ q : ℕ) (Y : ℝ), 0 < ℓ →
      majorPower h.natDegree * log X ≤ log (Y/q) →
      let U := sieveCutoff X
      1024*C*J (auxiliary hi ℓ) U * majorError U Y q ≤ exp (-F ε X) := by
  obtain ⟨A,hA,hj⟩ := J_le hi hk
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    sieve_error_small (majorPower_pos hk) he
      (by positivity : 0 < 1024*C*A) (h.natDegree-1)] with X hlog hbound
  intro ℓ q Y hℓ hy U
  refine le_trans ?_ (hbound (Y/q) hy)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mul_assoc (1024*C)]
  exact mul_le_mul_of_nonneg_left (hj ℓ hℓ X hlog) (by positivity)

end GroupIntersective
