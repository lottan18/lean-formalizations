import GroupIntersective.MinorFactors

/-! Section 8, Lemma 8.3, assuming the cited Weyl estimate of Rice.
The endpoint exists uniquely by endpoint_exists. The numerator is
retained, so the torus distance is witnessed by a specific reduced fraction. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

theorem lemma_8_3 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hB : Theorem_B_ii hi) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y δ θ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      let f := auxiliary hi ℓ
      let k := h.natDegree
      let K := (2^k:ℕ)
      let U := sieveCutoff X
      0 < Y → evalR f Y = X → 0 < δ → δ < 1 →
      D*(logWeight k X * exp (-F ε X)) ≤ δ/J f U →
      δ*X ≤ ‖weightHat w f U X Y θ‖ →
      ∃ (q : ℕ) (a : ℤ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
        (q:ℝ) ≤ X^η / δ^K ∧ |q*θ-a| ≤ X^η / (X*δ^(K+k)) := by
  obtain ⟨E,hE,hweyl⟩ := lemma_8_2 hi hk (PositiveShape.leading_pos hk hs) hB
  obtain ⟨C,B,hC,hB',hpartial⟩ := large_partial hi hk hs hw
  have hE0 : 0 < E := by linarith
  refine ⟨4*E*C,by positivity,?_⟩
  intro ε η he hη
  let k := h.natDegree
  let K := (2^k:ℕ)
  let α := (1:ℝ)/2/k
  have hk0 : 0 < k := by unfold k; omega
  have hα : 0 < α := by unfold α; positivity
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop hα).eventually_ge_atTop 2,endpoint_bounds hi hk hs he,
    minor_factors hi hk hs he hE hB' hC hη,
    hweyl ε 1 α (η/2) he one_pos hα (by positivity)]
    with X hX hlog hαX hybound hfactors hW
  intro ℓ Y δ θ hℓ hle f _ _ U hY hxy hδ hδ1 hl hwg
  let b := (f.leadingCoeff:ℝ)
  let Z := weylCutoff ε X
  let r := δ/(C*J f U)
  have hz : 0 < Z := exp_pos _
  have hJ : 0 < J f U := J_pos (by unfold f; rwa [auxiliary_degree hi hℓ]) _
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨hy2,hyX,hyb,_⟩ := hybound ℓ Y hℓ hle hY hxy
  obtain ⟨hb,hsml,hfac⟩ := hfactors ℓ hℓ hle
  have hb0 : 0 < b := one_pos.trans_le hb
  obtain ⟨ξ,N,hξ,hn,hny,hbig⟩ := hpartial ℓ X Y U θ δ hℓ hy2 hδ hxy hwg
  have hh : 4*E*(logWeight k X * exp (-F ε X)) ≤ r := by
    unfold r
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hJ] at hl
    exact le_trans (le_of_eq (by ring)) hl
  have hN : 0 < N := (mul_pos hr hY).trans_le hn
  have hlow : X^α ≤ N :=
    lower_N hk hX hY hN hz hb0 hyb (threshold_lower he hlog hE hh) hn hsml
  have hN2 : 2 ≤ N := hαX.trans hlow
  have hNX := hny.trans hyX
  let T := weylT k X b N
  have hT : 1 ≤ T := weylT_ge hk hlog hb hN2
  have ht0 : 0 < T := one_pos.trans_le hT
  obtain ⟨ht,hqsm⟩ := hfac N hN2 hNX
  have hwt := threshold_upper hlog hN hE hT hh (ht.trans hlow) he
  obtain ⟨q,a,hq,hcop,hu,herr⟩ := hW ℓ N (-θ+ξ/X) r hℓ (by simpa using hlow) hbig hwt
  let Q := (4*E*T*(C*J f U))^K
  have hQ : 0 < Q := by unfold Q; positivity
  have heq : (4*E*T/r)^K = Q/δ^K := by
    unfold r Q
    rw [div_div_eq_mul_div,div_pow]
  change (q:ℝ) ≤ (4*E*T/r)^K at hu
  change |q*(-θ+ξ/X)-a| ≤ (4*E*T/r)^K * (N^(η/2)/N^k) at herr
  rw [heq] at hu herr
  refine ⟨q,-a,hq,hcop.neg_left,?_⟩
  exact phase_change hk hη hX hN hNX hδ hδ1.le hQ
    (show 0 < b*(2*(C*J f U))^k by positivity) (show 0 < B*J f U by positivity)
    (endpoint_ratio hb0 hY (by positivity) hδ hyb hn) hξ hqsm hu herr

end GroupIntersective
