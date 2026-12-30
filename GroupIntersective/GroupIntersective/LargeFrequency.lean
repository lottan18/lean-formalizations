import GroupIntersective.Mass

/-! Section 11, the maximum Fourier coefficient in (11.2) and the
replacement by the balanced function to obtain (11.4). -/
noncomputable section
open Real Finset Polynomial Filter
namespace GroupIntersective

theorem fractions_card {D : ℝ} (hd : 0 ≤ D) : ((fractions D).card:ℝ) ≤ D^2 := by
  have hb : (fractions D).card ≤ ⌊D⌋₊^2 := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_product,card_range,Nat.card_Icc,sq]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.cast_le.mpr hb).trans
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (Nat.floor_le hd) _)

theorem maximum_frequency {A : Finset ℤ} {D X ξ ε α c : ℝ}
    (he : 0 < ε) (hd : 0 < D) (ha : 0 < α) (hx : 0 < X) (hc : 0 < c)
    (hm : c*α^2*X^2 ≤ frequencyMass ε D A ξ) :
    ∃ p ∈ fractions D, Real.sqrt c*α*X ≤ D*‖indicatorHat A (point p+ξ)‖ := by
  have hn : (fractions D).Nonempty := by
    by_contra! hempty
    rw [frequencyMass,hempty,sum_empty] at hm
    exact (show 0 < c*α^2*X^2 by positivity).not_ge hm
  let F := fun p => ‖indicatorHat A (point p+ξ)‖
  obtain ⟨p,hp,hmax⟩ := exists_max_image (fractions D) F hn
  refine ⟨p,hp,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,mul_pow,sq_sqrt hc.le,mul_pow]
  apply hm.trans
  calc
    _ ≤ ∑ _q ∈ fractions D, F p^2 := by
      apply sum_le_sum
      intro q hq
      have hq' := (mem_fractions.mp hq).1
      apply (mul_le_of_le_one_left (sq_nonneg _) (qDecay_le he (by omega))).trans
      exact pow_le_pow_left₀ (norm_nonneg _) (hmax q hq) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (fractions_card hd.le) (sq_nonneg _)

theorem equation_11_3 {A : Finset ℤ} {X ξ ε α c C E : ℝ}
    (he : 0 < ε) (hC : 1 ≤ C) (ha : 0 < α) (hx : 0 < X) (hc : 0 < c)
    (hE : 2*E*C ≤ Real.sqrt c)
    (hm : c*α^2*X^2 ≤ frequencyMass ε (arcCount ε C α) A ξ) :
    ∃ p ∈ fractions (arcCount ε C α),
      2*(E*α^(2+ε))*α*X ≤ ‖indicatorHat A (point p+ξ)‖ := by
  have hC0 : 0 < C := by linarith
  have hd : 0 < arcCount ε C α := by unfold arcCount; positivity
  obtain ⟨p,hp,hh⟩ := maximum_frequency he hd ha hx hc hm
  refine ⟨p,hp,le_of_mul_le_mul_left (le_trans ?_ hh) hd⟩
  rw [arcCount,Real.rpow_neg ha.le,
    show C*(α^(2+ε))⁻¹*(2*(E*α^(2+ε))*α*X) = 2*E*C*α*X by field_simp]
  gcongr

theorem classical_replacement {ε C E : ℝ} (he : 0 < ε) (hC : 1 ≤ C) (hE : 0 < E) :
    ∀ᶠ X : ℝ in atTop, ∀ α : ℝ, exp (-F ε X) ≤ α →
      arcCount ε C α ≤ E*α^(2+ε)*X := by
  have hc : 0 < C := by linarith
  filter_upwards [sharp_small he (by positivity : 0 < (2+ε)+(2+ε))
    (show 0 < C/E by positivity),tendsto_log_atTop.eventually_ge_atTop 1,
    Subpower.weyl he 1 one_pos] with X hs hl hz
  intro α ha
  have hp := (exp_pos _).trans_le ha
  have hb := (hs α ha).trans ((cutoff_le_weyl he hl).trans hz.2)
  rw [Real.rpow_one,Real.rpow_neg hp.le,Real.rpow_add hp] at hb
  rw [arcCount,Real.rpow_neg hp.le]
  field_simp at hb ⊢
  linarith

theorem equation_11_4 {ε C c : ℝ} (he : 0 < ε) (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ E : ℝ, 0 < E ∧ E < 1 ∧ ∀ᶠ X : ℝ in atTop, ∀ (A : Finset ℤ) (ξ : ℝ), A ⊆ box X →
      let α := density A X
      exp (-F ε X) ≤ α → α ≤ 2/3 → |ξ| ≤ arcRadius C α X →
      c*α^2*X^2 ≤ frequencyMass ε (arcCount ε C α) A ξ →
      ∃ p ∈ fractions (arcCount ε C α), E*α^(2+ε)*α*X ≤ ‖balancedHat A X (point p+ξ)‖ := by
  have hc0 : 0 < C := by linarith
  let E := min (1/2) (Real.sqrt c/(2*C))
  have hE : 0 < E := by unfold E; positivity
  have hE' : 2*E*C ≤ Real.sqrt c := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2*C)).mp
      (show E ≤ Real.sqrt c/(2*C) from min_le_right _ _)]
  refine ⟨E,hE,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  filter_upwards [eventually_gt_atTop 0,classical_replacement he hC hE,
    arc_parameters he hC (by decide : 2 ≤ 2)] with X hx herr harc
  intro A ξ hA α hl hu hξ hm
  have ha := (exp_pos _).trans_le hl
  obtain ⟨p,hp,hbig⟩ := equation_11_3 he hC ha hx hc hE' hm
  refine ⟨p,hp,?_⟩
  have hn := (harc α hl hu).1
  have hmem : point p+ξ ∈ away (arcCount ε C α) (arcRadius C α X) := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨p,hp,?_⟩
    change point p - _ ≤ point p+ξ ∧ point p+ξ ≤ point p + _
    rw [abs_le] at hξ
    constructor <;> linarith [hξ.1,hξ.2]
  have hsmall := equation_10_16 hx hA hn hmem
  rw [balancedHat_neg _ hA,indicatorHat_neg,← map_sub,Complex.norm_conj] at hsmall
  have htriangle := norm_le_norm_sub_add (indicatorHat A (point p+ξ)) (balancedHat A X (point p+ξ))
  rw [norm_sub_rev] at htriangle
  have hsmall' := hsmall.trans (mul_le_mul_of_nonneg_left (herr α hl) ha.le)
  linarith only [htriangle,hsmall',hbig]

end GroupIntersective
