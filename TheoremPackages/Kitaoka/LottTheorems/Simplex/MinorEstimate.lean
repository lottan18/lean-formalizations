import LottTheorems.Simplex.MinorFourier
import LottTheorems.Simplex.CountInput

/-! Proposition 7.1. The minor-arc bound for arbitrary inputs. -/
namespace LottTheorems.Simplex
noncomputable section
open MeasureTheory Finset Filter SimplexDensity.LatticeCount
open scoped Classical ENNReal

/-- Finite estimate with the matrix count exposed. The real scale of the
arcs may be chosen independently of the dyadic average. -/
theorem minor_estimate_of_matrix_bound {K d N : ℕ} [NeZero N] (Δ : Fin K → Point d)
    (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    {A : ℝ} (hA : 0 ≤ A)
    (hcount : ((orthogonalMatrixPairs (K/2) (K-K/2) (K+1) N).card : ℝ) ≤
      A*(N:ℝ)^((K+1)*K-2*(K/2)*(K-K/2)))
    (R : ℕ) (F : Fin K → Point d → ℝ)
    {Q r : ℝ} (hQ : 2 ≤ Q) (hQr : Q ≤ r) (hrN : r ≤ (N:ℝ)) :
    ‖arcContribution Δ N R F (torusMajorArcs Q r)ᶜ‖ ≤
      minorConstant K d A * Q^(-(minorGamma K d/(K.choose 2:ℝ))) *
        (N:ℝ)^((K:ℝ)*d/2-2*(K.choose 2)) * ∏ i, Real.sqrt (∑ x ∈ box d N, F i x ^ 2) := by
  let s := (torusMajorArcs (K := K) Q r)ᶜ
  refine (arcContribution_norm_le Δ N R F s).trans ?_
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc := minorConstant_nonneg K d hA
  have hq0 : 0 ≤ Q := by linarith
  have hp : 0 ≤ ∏ i, Real.sqrt (∑ x ∈ box d N, F i x ^ 2) :=
    prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hi : IntegrableOn (fun β ↦ ‖configurationFourierSum N F β‖) s :=
    (integrableOn_univ.mp ((continuous_configurationFourierSum N F).norm.continuousOn.integrableOn_compact
      isCompact_univ)).integrableOn
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫⁻ β in s, ENNReal.ofReal (minorInputScale N F) *
        ENNReal.ofReal (minorProduct N (2*balancedCutTau K d) β) := by
      apply lintegral_mono
      intro β
      dsimp only
      rw [← ENNReal.ofReal_mul (minorInputScale_nonneg N F)]
      exact ENNReal.ofReal_le_ofReal (minor_configuration_product hK F β)
    _ = ENNReal.ofReal (minorInputScale N F) *
        ∫⁻ β in s, ENNReal.ofReal (minorProduct N (2*balancedCutTau K d) β) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      refine (mul_le_mul_right (minorProduct_integral hK hd hA hcount hQ hQr hrN) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (minorInputScale_nonneg N F)]
      congr 1
      unfold minorInputScale
      rw [sub_eq_add_neg, Real.rpow_add hn]
      ring

/-- For any fixed exponent strictly between zero and one, the real cutoff
eventually lies between two and the integer scale ⌊N/B⌋. -/
theorem minor_scale_range {B : ℕ} (hB : 1 < B) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ)^κ ∧ (N:ℝ)^κ ≤ (↑(N/B : ℕ) : ℝ) := by
  have h₁ := (tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ := (tendsto_rpow_atTop (sub_pos.mpr hκ1)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h₁.eventually (eventually_ge_atTop 2),
    h₂.eventually (eventually_ge_atTop (2*(B:ℝ))), eventually_gt_atTop 0] with N hQ hR hN
  change 2 ≤ (N:ℝ)^κ at hQ
  change 2*(B:ℝ) ≤ (N:ℝ)^(1-κ) at hR
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hb : 0 < B := by omega
  have hb' : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  have hr : 2*(B:ℝ) * (N:ℝ)^κ ≤ (N:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hn.le κ)).trans_eq ?_
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  have hdiv : (N:ℝ) < (B:ℝ) * (↑(N/B : ℕ) : ℝ) + B := by
    have h₃ := Nat.mod_add_div N B
    have h₄ := Nat.mod_lt N hb
    exact_mod_cast (show N < B*(N/B)+B by omega)
  refine ⟨hQ, ?_⟩
  by_contra! h
  linarith [mul_lt_mul_of_pos_left h hb', mul_le_mul_of_nonneg_left hQ hb'.le]

/-- Proposition 7.1 at the moving cutoff of §9, conditional only on the
primitive sublattice mean theorem used for the matrix estimate. -/
theorem global_minor_of_matrix {K d B : ℕ} (Δ : Fin K → Point d)
    (model : BalancedMatrixBound K) (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    (hB : 1 < B) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∃ Nm : ℕ, ∀ N > Nm, ∀ F : Fin K → Point d → ℝ,
      ‖arcContribution Δ N (N/B) F (torusMajorArcs ((N:ℝ)^κ) (↑(N/B : ℕ) : ℝ))ᶜ‖ ≤
        C * ((N:ℝ)^κ)^(-(γ/(K.choose 2:ℝ))) * (N:ℝ)^((K:ℝ)*d/2-2*(K.choose 2)) *
          ∏ i, Real.sqrt (∑ x ∈ box d N, F i x ^ 2) := by
  obtain ⟨A,hA,hcount⟩ := model
  obtain ⟨Nm,hm⟩ := eventually_atTop.1 (minor_scale_range hB hκ hκ1)
  refine ⟨minorConstant K d A, minorGamma K d, minorConstant_nonneg K d hA.le,
    (minor_cut_gamma_pos hK hd).1, Nm, ?_⟩
  intro N hN F
  have hn : 0 < N := by omega
  let _ : NeZero N := ⟨hn.ne'⟩
  obtain ⟨hQ,hQr⟩ := hm N hN.le
  exact minor_estimate_of_matrix_bound Δ hK hd hA.le (hcount N hn) (N/B) F hQ hQr
    (Nat.cast_le.mpr (Nat.div_le_self N B))

theorem global_minor_of_kim {K d B : ℕ} (Δ : Fin K → Point d)
    (model : KimMeanModel (K+1)) (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    (hB : 1 < B) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∃ Nm : ℕ, ∀ N > Nm, ∀ F : Fin K → Point d → ℝ,
      ‖arcContribution Δ N (N/B) F (torusMajorArcs ((N:ℝ)^κ) (↑(N/B : ℕ) : ℝ))ᶜ‖ ≤
        C * ((N:ℝ)^κ)^(-(γ/(K.choose 2:ℝ))) * (N:ℝ)^((K:ℝ)*d/2-2*(K.choose 2)) *
          ∏ i, Real.sqrt (∑ x ∈ box d N, F i x ^ 2) :=
  global_minor_of_matrix Δ (balancedMatrixBound_of_kim model) hK hd hB hκ hκ1

end
end LottTheorems.Simplex
