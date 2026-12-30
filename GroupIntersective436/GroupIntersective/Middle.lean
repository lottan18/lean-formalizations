import GroupIntersective.MinorArc

/-! The middle interval in the proof of Lemma 10.3. Establish
existence and uniform length before using the sieve. -/
noncomputable section
open Real Polynomial Filter GroupIntersective.Sieve
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) (hs : PositiveShape h)

include hs in
theorem auxiliary_strict {ℓ : ℕ} (hℓ : 0 < ℓ) :
    StrictMonoOn (evalR (auxiliary hi ℓ)) (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_evalR _).continuousOn
  intro x hx
  unfold evalR
  rw [((auxiliary hi ℓ).hasDerivAt_aeval x).deriv]
  exact (equation_4_4 hi hs hℓ (t:=x) (interior_subset hx)).2.1

include hk in
theorem auxiliary_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ ℓ : ℕ, 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      evalR (auxiliary hi ℓ) 1 < X/4 := by
  let D := ((h.natDegree:ℝ)+1)*(coefficientConstant h:ℝ)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (by exact_mod_cast coefficientConstant_nonneg h)
  filter_upwards [eventually_gt_atTop 0,eventual_scale_small he (2*D+1) (by positivity)
      (h.natDegree-1)] with X hx hbound
  intro ℓ hℓ hle
  have hb : evalR (auxiliary hi ℓ) 1 ≤ D*(ℓ:ℝ)^(h.natDegree-1) := by
    rw [show evalR (auxiliary hi ℓ) 1 = (((auxiliary hi ℓ).eval 1:ℤ):ℝ) by
      simpa using evalR_int (auxiliary hi ℓ) 1]
    unfold D
    exact_mod_cast (le_abs_self _).trans (auxiliary_one_bound hi (by omega) hℓ)
  linarith [hbound ℓ hle,show (0:ℝ) ≤ (ℓ:ℝ)^(h.natDegree-1) by positivity]

include hs in
theorem middle_points {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y : ℝ}
    (hx : 0 < X) (hy : 1 ≤ Y) (he : evalR (auxiliary hi ℓ) Y = X)
    (hl : evalR (auxiliary hi ℓ) 1 < X/4) :
    let f := auxiliary hi ℓ
    ∃ u v : ℝ, 1 < u ∧ u < v ∧ v ≤ Y ∧ evalR f u = X/4 ∧ evalR f v = 3*X/4 := by
  intro f
  have hr := intermediate_value_Icc hy (continuous_evalR f).continuousOn
  obtain ⟨u,hu,he₁⟩ := hr (show X/4 ∈ Set.Icc _ _ from ⟨hl.le,by rw [he]; linarith⟩)
  obtain ⟨v,hv,he₂⟩ := hr (show 3*X/4 ∈ Set.Icc _ _ from
    ⟨by unfold f; linarith,by rw [he]; linarith⟩)
  have hm := auxiliary_strict hi hs hℓ
  refine ⟨u,v,?_,?_,hv.2,he₁,he₂⟩
  · exact (hm.lt_iff_lt (show (1:ℝ) ∈ Set.Ici 1 by simp) hu.1).mp (hl.trans_eq he₁.symm)
  · exact (hm.lt_iff_lt hu.1 hv.1).mp (by change evalR f u < evalR f v; linarith)

include hk hs in
theorem middle_length {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y u v : ℝ),
      0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X → 0 < Y → 0 < u → 0 < v →
      let f := auxiliary hi ℓ
      evalR f Y = X → evalR f u = X/4 → evalR f v = 3*X/4 →
      c*Y ≤ v-u ∧ majorPower h.natDegree * log X ≤ log (v-u) := by
  have hk0 : 0 < h.natDegree := by omega
  let r := (1:ℝ)/h.natDegree
  let a := ((3:ℝ)/4)^r - ((1:ℝ)/4)^r
  have ha : 0 < a := sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num)
    (by unfold r; positivity))
  let R := (h.natDegree:ℝ)*coefficientConstant h+1
  let δ := majorPower h.natDegree
  have hd : 0 < δ := majorPower_pos hk
  have hβ : (δ*2)*h.natDegree < 1 := by unfold δ majorPower; field_simp; norm_num
  have ht := tendsto_rpow_atTop hd
  have ht' := tendsto_rpow_atTop (show 0 < δ*2 by positivity)
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,endpoint_lower hi hk hs he hβ,
    ht.eventually_ge_atTop (2/a),ht'.eventually_ge_atTop (2*(a*R+2*R)/a)]
    with X hx hbound h1 h2
  intro ℓ Y u v hℓ hle hy hu hv f hY hu' hv'
  let t := (X/(f.leadingCoeff:ℝ))^r
  have hlow := hbound ℓ Y hℓ hle hy hY
  have hlarge := (div_le_iff₀ ha).mp (h2.trans hlow)
  have hx0 : 0 < X := by linarith
  have hp := PositiveShape.leading_pos hk hs
  have hb : 0 < (f.leadingCoeff:ℝ) := by unfold f; exact_mod_cast auxiliary_leading_pos hi hℓ hp
  have hyt : Y-t ≤ R := (abs_le.mp (lemma_4_3 hi hk hp hℓ hx0 hy hY)).2
  have hr {z c : ℝ} (hz : 0 < z) (hc : 0 < c) (he : evalR f z = c*X) :
      |z-c^r*t| ≤ R := by
    unfold t
    rw [← Real.mul_rpow hc.le (by positivity),← mul_div_assoc]
    exact lemma_4_3 hi hk hp hℓ (by positivity) hz he
  have hut := (abs_le.mp (hr hu (by norm_num : (0:ℝ)<1/4) (by linarith))).2
  have hvt := (abs_le.mp (hr hv (by norm_num : (0:ℝ)<3/4) (by linarith))).1
  have hgap : a/2*Y ≤ v-u := by
    have hres : a*t-2*R ≤ v-u := by unfold a; linarith
    linarith [mul_le_mul_of_nonneg_left hyt ha.le]
  have hpow : X^δ ≤ v-u := by
    apply le_trans _ ((mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ a/2)).trans hgap)
    rw [mul_two,Real.rpow_add hx0,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith [(div_le_iff₀ ha).mp h1])
  exact ⟨hgap,by simpa only [log_rpow hx0] using log_le_log (by positivity) hpow⟩

end GroupIntersective
