import GroupIntersective.Increment

/-! Section 5, Lemma 5.2 and Remark 5.3. We express the losses and
density gains in logarithms. -/
noncomputable section
open Real
namespace GroupIntersective

/-- Equation (5.2) implies (5.1) by the inequality t ≤ t^r on [0,1].
Here u = log X and v = log X'. -/
theorem power_drop {u v r : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u) (hr : r ≤ 1) :
    u^r - v^r ≤ (u-v) * u^(r-1) := by
  have h := self_le_rpow_of_le_one (div_nonneg hv hu.le)
    ((div_le_iff₀ hu).mpr (by simpa using hvu)) hr
  rw [Real.div_rpow hv hu.le] at h
  have h' := (le_div_iff₀ (rpow_pos_of_pos hu r)).mp h
  rw [rpow_sub hu, rpow_one]
  calc
    _ ≤ u^r - v/u*u^r := sub_le_sub_left h' _
    _ = _ := by field_simp

/-- Lemma 5.2 with explicit sufficient bounds on the constants.
Consequently any smaller positive c₀ also works, as in Remark 5.3. -/
theorem step_back {K : Constants} {ε X Y α β c₀ : ℝ} (he : 0 < ε)
    (hc : 0 < c₀) (hcost : c₀ * K.cost ≤ K.gain) (hx : 0 < X)
    (hX : 1 ≤ log X) (hY : 1 ≤ Y) (hyx : Y ≤ X)
    (ha : 0 < α) (hu : α ≤ 1) (hb : 0 < β)
    (hl : exp (-K.c * F ε X) < α) (h : Increment K ε X Y α β)
    (hs : β ≤ exp (-c₀ * F ε Y)) : α ≤ exp (-c₀ * F ε X) := by
  have hy : 0 < Y := by linarith
  obtain ⟨j,_,hlen,hgain⟩ := K.increment_logs he hX hx hy ha hu hl h
  have hlogs : log Y ≤ log X := log_le_log hy hyx
  have hpos : 0 < log X := by linarith
  have hr := (exponent_bounds he).2
  have hpow := power_drop hpos (log_nonneg hY) hlogs (show exponent ε ≤ 1 by linarith)
  have hscale : (log X)^((1:ℝ)/2) * (log X)^(exponent ε-1) ≤ 1 := by
    rw [← rpow_add hpos]
    exact rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hstep : c₀ * (F ε X - F ε Y) ≤ K.gain * j := by
    calc
      _ ≤ c₀ * ((log X - log Y) * (log X)^(exponent ε-1)) :=
        mul_le_mul_of_nonneg_left hpow hc.le
      _ ≤ c₀ * ((K.cost * (log X)^((1:ℝ)/2) * j) * (log X)^(exponent ε-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (by positivity)) hc.le
      _ = (c₀*K.cost*j) * ((log X)^((1:ℝ)/2) * (log X)^(exponent ε-1)) := by ring
      _ ≤ c₀*K.cost*j := mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg hc.le K.cost_pos.le) (by positivity)) hscale
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)
  rw [← log_le_iff_le_exp ha]
  have hs' := (log_le_iff_le_exp hb).mpr hs
  linarith only [hstep,hgain,hs']

theorem lemma_5_2 (K : Constants) {ε : ℝ} (he : 0 < ε) :
    ∃ c₀ Xmin : ℝ, 0 < c₀ ∧ c₀ ≤ K.c ∧ K.C ≤ Xmin ∧
      ∀ {X Y α β : ℝ}, Xmin ≤ X → 1 ≤ Y → Y ≤ X →
      0 < α → α ≤ 2/3 → 0 < β →
      exp (-K.c * F ε X) < α → Increment K ε X Y α β →
      β ≤ exp (-c₀ * F ε Y) → α ≤ exp (-c₀ * F ε X) := by
  have hp := K.gain_pos
  have hq := K.cost_pos
  have hu := K.hc
  refine ⟨min K.c (K.gain/K.cost),max K.C (exp 1),by positivity,min_le_left _ _,
    le_max_left _ _,?_⟩
  intro X Y α β hX hY hyx ha hu' hb hl hi hs
  have hx := (le_max_right _ _).trans hX
  have hx' := (exp_pos _).trans_le hx
  exact step_back he (by positivity) ((le_div_iff₀ hq).mp (min_le_right _ _))
    hx' ((le_log_iff_exp_le hx').mpr hx) hY hyx ha (by linarith) hb hl hi hs

end GroupIntersective
