import TwoSquares.Minor

/-! The Cauchy–Schwarz step of Proposition 6.3, before taking real parts. -/
noncomputable section
namespace TwoSquares.Minor
open Finset Filter Real Profile

def envelope (s t : Finset ℕ) (w b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ p ∈ s ×ˢ s, (w p.1 * w p.2) * ‖wave t b (exponent θ p.1 p.2)‖

theorem moment_envelope {s : Finset ℕ} (t : Finset ℕ) {w : ℕ → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hm : ∑ x ∈ s, w x = 1) (b : ℕ → ℝ) (θ : ℝ) :
    (envelope s t w b θ)^2 ≤ ∑ v ∈ t, ∑ u ∈ t, correlation s w b θ v u := by
  have hmass : ∑ p ∈ s ×ˢ s, w p.1*w p.2 = 1 := by
    rw [sum_product, ← sum_mul_sum, hm, one_mul]
  have hpos (p : ℕ × ℕ) (hp : p ∈ s ×ˢ s) : 0 ≤ w p.1*w p.2 :=
    mul_nonneg (hw _ (mem_product.mp hp).1) (hw _ (mem_product.mp hp).2)
  have hcs := mean_square hpos hmass (fun p ↦ (‖wave t b (exponent θ p.1 p.2)‖:ℂ))
  simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hcs
  apply hcs.trans_eq
  simp only [energy, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_product, correlation, spatial]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  have he : exponent θ x y v - exponent θ x y u =
      ((x : ℝ)^2 + (y : ℝ)^2) * (((v : ℝ)^2 - (u : ℝ)^2) * θ) := by
    unfold exponent
    ring
  rw [he]
  ring

theorem envelope_bound {s t : Finset ℕ} {K V : ℕ} (hk : ∀ x ∈ s, x ≤ K)
    (hv : ∀ v ∈ t, v ≤ V) {w b : ℕ → ℝ} {B : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ B)
    (hm : ∑ x ∈ s, w x = 1) (hb : ∀ v ∈ t, 0 ≤ b v ∧ b v ≤ 1)
    {θ : ℝ} {r : ℚ} (hr : |θ - r| ≤ 1 / (r.den : ℝ)^2) {δ : ℝ} (hd : 0 < δ) :
    (envelope s t w b θ)^2 ≤ t.card + 2 * divisorLoss V δ *
      (s.card * (B^2*(V : ℝ)^2) + 2 * divisorLoss K δ * B^2 *
      (((K : ℝ)^2 / r.den + 1) * (3*(V : ℝ)^2 + r.den * (1 + Real.log (r.den : ℝ))))) := by
  apply (moment_envelope t (fun x hx ↦ (hw x hx).1) hm b θ).trans
  let g (n : ℕ) := ‖quad s w (n*θ)‖^2
  have hdiag (v : ℕ) (hv : v ∈ t) : correlation s w b θ v v ≤ 1 := by
    have hz : spatial s w 0 = 1 := by simp [spatial, ← mul_sum, hm]
    simpa only [correlation, sub_self, zero_mul, hz, mul_one] using
      mul_le_one₀ (hb v hv).2 (hb v hv).1 (hb v hv).2
  have hoff (v : ℕ) (hvt : v ∈ t) (u : ℕ) (hut : u ∈ t) (h : u < v) :
      correlation s w b θ v u ≤ g (v^2-u^2) ∧ correlation s w b θ u v ≤ g (v^2-u^2) := by
    have he : correlation s w b θ u v = correlation s w b θ v u := by
      rw [correlation, correlation, ← neg_sub ((v : ℝ)^2), neg_mul, spatial_neg,
        mul_comm (b u)]
    rw [he, and_self, correlation, show g (v^2-u^2) = ‖quad s w (((v : ℝ)^2 - (u : ℝ)^2)*θ)‖^2 by
      unfold g; rw [Nat.cast_sub (Nat.pow_le_pow_left h.le 2)]; push_cast; rfl]
    apply (mul_le_mul_of_nonneg_left (spatial_le _ _ _)
      (mul_nonneg (hb v hvt).1 (hb u hut).1)).trans
    exact mul_le_of_le_one_left (sq_nonneg _)
      (mul_le_one₀ (hb v hvt).2 (hb u hut).1 (hb u hut).2)
  have hc := double_sum_bound hv (g := g) (fun _ ↦ sq_nonneg _) hdiag hoff hd
  rw [mul_one] at hc
  apply hc.trans
  have ha := average_bound hk hw hr (V^2) hd
  rw [Nat.cast_pow] at ha
  exact add_le_add_right (mul_le_mul_of_nonneg_left ha
    (mul_nonneg zero_le_two (divisorLoss_nonneg V hd))) _

def logWindow (H : ℝ) := √(40 * log H)

theorem logWindow_bounds {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ H : ℝ in atTop, 0 < logWindow H ∧ logWindow H ≤ H^τ := by
  have he := (isLittleO_log_rpow_atTop (show 0 < τ*2 by positivity)).bound
    (by norm_num : (0:ℝ) < 1/40)
  filter_upwards [he, eventually_gt_atTop (1:ℝ)] with H h hh
  have hp : 0 < H := by linarith
  have hl := log_pos hh
  simp only [Real.norm_eq_abs, abs_of_pos hl,
    Real.rpow_mul hp.le] at h
  norm_num at h
  unfold logWindow
  refine ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  linarith

theorem logWindow_tail {H : ℝ} (hh : 1 ≤ H) :
    exp (-(logWindow H ^2/2)) * (1 + 2*H^2) ≤ 3 := by
  have hp : 0 < H := by linarith
  rw [logWindow,Real.sq_sqrt (mul_nonneg (by norm_num) (log_nonneg hh)),
    show -(40*log H/2) = -(20*log H) by ring, exp_neg,
    show exp (20*log H) = H^20 by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp]; push_cast; ring_nf]
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [one_le_pow₀ (n:=20) hh, pow_le_pow_right₀ hh (show 2 ≤ 20 by norm_num)]

theorem envelope_scale (u : Profile) {σ τ : ℝ} (hs : 0 < σ) (hs' : σ < 1/4)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ∀ r : ℚ, Q H σ < r.den → (r.den : ℝ) ≤ H^4 / Q H σ →
    |θ - r| ≤ 1 / (r.den : ℝ)^2 →
    (envelope (grid H) (dilationGrid H (logWindow H)) (u.prob H) (gauss H) θ)^2 ≤
      121 * H^2 * (H^τ)^6 / Q H σ := by
  filter_upwards [eventually_ge_atTop (2:ℝ), u.prob_eventually ht, u.total_eventually_pos,
    divisor_eventually ht, log_eventually ht, logWindow_bounds ht] with H hH hw hmass hd hl hL
  intro θ r hq hq' hr
  have hh : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  let E := H^τ
  let K := ⌊2*H⌋₊
  let V := ⌊H*logWindow H⌋₊
  have hE : 1 ≤ E := Real.one_le_rpow hh ht.le
  have hEH : E ≤ H := (Real.rpow_le_rpow_of_exponent_le hh ht').trans (Real.rpow_one _).le
  have hEp : 0 < E := by linarith
  have hQ : 1 ≤ Q H σ := Real.one_le_rpow hh (by linarith : 0 ≤ 1 - 4*σ)
  have hQH : Q H σ ≤ H := (Real.rpow_le_rpow_of_exponent_le hh
    (by linarith : 1-4*σ ≤ 1)).trans (Real.rpow_one _).le
  have hK : (K : ℝ) ≤ 2*H := Nat.floor_le (by positivity)
  have hV : (V : ℝ) ≤ H*E := (Nat.floor_le (mul_nonneg hp.le hL.1.le)).trans
    (mul_le_mul_of_nonneg_left hL.2 hp.le)
  have hK' : ∀ x ∈ grid H, x ≤ K := fun x hx ↦ (mem_Icc.mp hx).2
  have hV' : ∀ x ∈ dilationGrid H (logWindow H), x ≤ V := fun x hx ↦ Nat.le_of_lt_succ (mem_range.mp hx)
  have hKc : ((grid H).card : ℝ) ≤ 2*H := by simpa [grid, Nat.card_Icc] using hK
  have hVc : ((dilationGrid H (logWindow H)).card : ℝ) ≤ 2*H*E := by
    rw [dilationGrid, card_range, Nat.cast_add, Nat.cast_one]
    change (V : ℝ) + 1 ≤ _
    nlinarith
  have hδ : 0 < τ/8 := by positivity
  apply (envelope_bound hK' hV' hw (u.prob_mass hmass)
    (fun v _ ↦ ⟨(gauss_pos H v).le, gauss_le_one H v⟩) hr hδ).trans
  have hq1 := hQ.trans hq.le
  have hlog := hl _ hq1 (hq'.trans (div_le_self (by positivity) hQ))
  have hsp := spacing_scale hh hE hQ hQH (Nat.cast_nonneg _) hK (Nat.cast_nonneg _) hV
    hq.le hq' hlog
  have hl0 := Real.log_nonneg hq1
  exact total_scale hh hE hQ hQH (Nat.cast_nonneg _) hKc hVc
    (divisorLoss_nonneg _ hδ) (hd K (by nlinarith))
    (hd V (by nlinarith)) (by positivity) hsp (Nat.cast_nonneg _) hV

end TwoSquares.Minor
