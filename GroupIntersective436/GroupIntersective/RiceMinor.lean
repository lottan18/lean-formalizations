import GroupIntersective.RiceInverse
import GroupIntersective.RiceInterface

/-! # Section 8, Lemma 8.3
This is the same partial summation, scale lower bound and final phase
change as in Minor.lean. Split the allowed η/2 equally between the
minor-arc approximation and the subpower factors. The conclusion is
identical to the one used in Section 10.
-/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective.Rice

theorem lemma_8_3 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) : MinorEstimate hi w := by
  obtain ⟨E,hE,hweyl⟩ := lemma_8_2 hi hk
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
    minor_factors hi hk hs he hE hB' hC (show 0 < η/2 by positivity),
    hweyl ε α (η/4) he hα (by positivity)]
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

  obtain ⟨_,hqsm⟩ := hfac N hN2 hNX
  obtain ⟨q,a,hq,hcop,hu,herr⟩ := hW ℓ N (-θ+ξ/X) r hℓ hle hlow hNX hb hbig hh
  let Q := (4*E*T*(C*J f U))^K
  have hQ : 0 < Q := by unfold Q; positivity
  have hx : 0 < X := by linarith
  have hr1 : r ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hN).mp
    rw [one_mul]
    exact hbig.trans (weylSum_le _ hN.le _ _)
  have hQδ : δ^K ≤ Q := by
    have hd : δ ≤ C*J f U := by
      simpa using (div_le_iff₀ (by positivity : 0 < C*J f U)).mp hr1
    apply pow_le_pow_left₀ hδ.le
    exact hd.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
  have hsmall : X^(η/4) * Q * (b*(2*(C*J f U))^k + B*J f U + 1) ≤ X^(η/2) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hqsm (by positivity : 0 ≤ X^(η/4))).trans_eq
      (by rw [← Real.rpow_add hx]; congr 1; ring)
  have hscale : X^(η/4) ≤ X^(η/4)*Q/δ^K :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hQδ (by positivity))
  refine ⟨q,-a,hq,hcop.neg_left,?_⟩
  apply phase_change hk hη hX hN hNX hδ hδ1.le (by positivity : 0 < X^(η/4)*Q)
    (show 0 < b*(2*(C*J f U))^k by positivity) (show 0 < B*J f U by positivity)
    (endpoint_ratio hb0 hY (by positivity) hδ hyb hn) hξ hsmall (hu.trans hscale)
  apply herr.trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hscale.trans (le_mul_of_one_le_right
    (by positivity) (one_le_rpow (by linarith) (by positivity)))) (by positivity)

end GroupIntersective.Rice
