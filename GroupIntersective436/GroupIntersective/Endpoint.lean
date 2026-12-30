import GroupIntersective.Subpower

/-! The endpoint Y and the uniform use of Lemma 4.3 after (8.15). -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) (hs : PositiveShape h)

private theorem map_deg (h : ℤ[X]) (hk : 2 ≤ h.natDegree) :
    0 < (h.map (algebraMap ℤ ℝ)).degree := by
  let p := h.map (algebraMap ℤ ℝ)
  have he : p.natDegree = h.natDegree := natDegree_map_eq_of_injective
    (by exact Int.cast_injective) h
  have hp : p ≠ 0 := by intro hp; simp [hp] at he; omega
  rw [degree_eq_natDegree hp,he]
  exact_mod_cast (show 0 < h.natDegree by omega)

include hk hs in
theorem PositiveShape.leading_pos : 0 < h.leadingCoeff := by
  by_contra! hn
  let p := h.map (algebraMap ℤ ℝ)
  have hp : p.leadingCoeff ≤ 0 := by
    unfold p
    rw [leadingCoeff_map_of_injective (by exact Int.cast_injective)]
    simpa
  obtain ⟨x,hx,hpx⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((p.tendsto_atBot_of_leadingCoeff_nonpos (map_deg h hk) hp).eventually
      (eventually_lt_atBot 0))).exists
  have hh : aeval x h < 0 := by simpa only [p,eval_map_algebraMap] using hpx
  exact (hs x hx).1.not_gt hh

include hk hs in
theorem endpoint_exists {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ ℓ : ℕ, 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      ∃! Y : ℝ, 1 ≤ Y ∧ evalR (auxiliary hi ℓ) Y = X := by
  let A := ((h.natDegree:ℝ)+1) * (coefficientConstant h:ℝ)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (by exact_mod_cast coefficientConstant_nonneg h)
  filter_upwards [eventual_scale_small he (A+1) (by positivity) (h.natDegree-1),
    eventually_gt_atTop 1] with X hsmall hX
  intro ℓ hℓ hle
  let f := auxiliary hi ℓ
  have hf : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  have h0 : evalR f 1 ≤ X := by
    have hb : ((f.eval 1:ℤ):ℝ) ≤ A * (ℓ:ℝ)^(h.natDegree-1) := by
      unfold A f
      exact_mod_cast (le_abs_self _).trans (auxiliary_one_bound hi (by omega) hℓ)
    have he : evalR f 1 = ((f.eval 1:ℤ):ℝ) := by simpa using evalR_int f 1
    rw [he]
    exact hb.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)).trans ((hsmall ℓ hle).trans (by linarith)))
  let p := f.map (algebraMap ℤ ℝ)
  have hp : 0 ≤ p.leadingCoeff := by
    unfold p
    rw [leadingCoeff_map_of_injective (by exact Int.cast_injective)]
    simpa using (auxiliary_leading_pos hi hℓ (PositiveShape.leading_pos hk hs)).le
  obtain ⟨t,ht,htx⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((p.tendsto_atTop_of_leadingCoeff_nonneg (map_deg f hf) hp).eventually_ge_atTop X)).exists
  have hh : X ≤ evalR f t := by simpa only [p,evalR,eval_map_algebraMap] using htx
  obtain ⟨Y,hY,hfY⟩ := intermediate_value_Icc ht (continuous_evalR f).continuousOn
    (show X ∈ Set.Icc _ _ from ⟨h0,hh⟩)
  refine ⟨Y,⟨hY.1,hfY⟩,?_⟩
  have hm : StrictMonoOn (evalR f) (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_evalR _).continuousOn
    intro x hx
    unfold evalR
    rw [(f.hasDerivAt_aeval x).deriv]
    exact (equation_4_4 hi hs hℓ (t:=x) (interior_subset hx)).2.1
  exact fun y hy => hm.injOn hy.1 hY.1 (hy.2.trans hfY.symm)

include hk hs in
theorem endpoint_bounds {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      0 < Y → evalR (auxiliary hi ℓ) Y = X →
      let b := ((auxiliary hi ℓ).leadingCoeff:ℝ)
      2 ≤ Y ∧ Y ≤ X ∧ X ≤ b*(2*Y)^h.natDegree ∧ Y^h.natDegree ≤ (2:ℝ)^h.natDegree*X := by
  let k := h.natDegree
  have hk' : 0 < k := by unfold k; omega
  let R := (k:ℝ)*(coefficientConstant h:ℝ)+1
  have hc : 0 ≤ (coefficientConstant h:ℝ) := by exact_mod_cast coefficientConstant_nonneg h
  have hr : 0 < R := by unfold R; positivity
  have ht := (Subpower.const (show 0 ≤ (2*(R+2))^k by positivity)).mul (bMax_slow h he)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop ((2:ℝ)^k),ht 1 one_pos]
    with X hx hX hmax
  intro ℓ Y hℓ hle hY hxy b
  have ha := PositiveShape.leading_pos hk hs
  have hb : 1 ≤ b := by unfold b; exact_mod_cast (show (1:ℤ) ≤ _ from auxiliary_leading_pos hi hℓ ha)
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < X := by linarith
  let t := (X/b)^((1:ℝ)/k)
  have ht0 : 0 < t := by unfold t; positivity
  have heq : t^k = X/b := by
    unfold t
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hk'.ne']
  have hbig : 2*(R+2) ≤ t := by
    apply le_of_pow_le_pow_left₀ hk'.ne' ht0.le
    rw [heq,le_div_iff₀ hb0]
    apply (mul_le_mul_of_nonneg_left (b_le hi hk hℓ hle) (by positivity)).trans
    simpa using hmax.2
  have hg : |Y-t| ≤ R := lemma_4_3 hi hk ha hℓ hx0 hY hxy
  obtain ⟨hl,hu⟩ := abs_le.mp hg
  have hupper : Y^k ≤ (2:ℝ)^k*X := calc
    _ ≤ (2*t)^k := pow_le_pow_left₀ hY.le (by linarith) _
    _ ≤ _ := by
      rw [mul_pow,heq]
      exact mul_le_mul_of_nonneg_left (div_le_self hx0.le hb) (by positivity)
  refine ⟨by linarith,?_,?_,hupper⟩
  · apply le_of_pow_le_pow_left₀ hk'.ne' hx0.le
    exact hupper.trans ((mul_le_mul_of_nonneg_right hX hx0.le).trans
      ((sq X).symm.le.trans (pow_le_pow_right₀ hx.le hk)))
  · rw [mul_comm,← div_le_iff₀ hb0,← heq]
    exact pow_le_pow_left₀ ht0.le (by linarith) _

end GroupIntersective
