import GroupIntersective.FourierMass

/-! Equation (10.11). Cauchy–Schwarz and Parseval applied after the
minor arc supremum estimate. -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
namespace GroupIntersective

theorem integral_CS {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    (∫ x in Set.Icc a b, ‖f x‖ * ‖g x‖) ≤
      Real.sqrt (∫ x in Set.Icc a b, ‖f x‖^2) * Real.sqrt (∫ x in Set.Icc a b, ‖g x‖^2) := by
  have hmem {F : ℝ → ℂ} (hc : Continuous F) :
      MemLp (fun x => ‖F x‖) (ENNReal.ofReal 2) (volume.restrict (Set.Icc a b)) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn F (Set.Icc a b) from hc.continuousOn)
    refine MemLp.of_bound hc.norm.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards with x hx
    simpa using hC x hx
  have hpos (F : ℝ → ℂ) :
      0 ≤ᵐ[volume.restrict (Set.Icc a b)] (fun x => ‖F x‖) :=
    Filter.Eventually.of_forall fun x => norm_nonneg _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (hpos f) (hpos g) (hmem hf) (hmem hg)
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h

theorem minor_mass {A : Finset ℤ} {X t : ℝ} (hx : 0 < X) (hA : A ⊆ box X)
    {g : ℝ → ℂ} {S : Set ℝ} (hs : MeasurableSet S) (hsub : S ⊆ Set.Icc t (t+1))
    (hsmall : ∀ ξ ∈ S, ‖g ξ‖ ≤ density A X/512*X) :
    ‖∫ ξ in S, trilinear A X g ξ‖ ≤ density A X^2*X^2/512 := by
  let F := indicatorHat A
  let G := fun ξ => balancedHat A X (-ξ)
  let B := density A X/512*X
  have hb : 0 ≤ B := by unfold B density; positivity
  have hc : Continuous F := continuous_indicatorHat A
  have hd : Continuous G := (continuous_balancedHat A X).comp continuous_neg
  have hi : IntegrableOn (fun ξ => ‖F ξ‖ * ‖G ξ‖ * B) (Set.Icc t (t+1)) :=
    ((hc.norm.mul hd.norm).mul continuous_const).integrableOn_Icc
  have hu := integral_CS hc hd t (t+1)
  have hm : (∫ ξ in Set.Icc t (t+1), ‖F ξ‖ * ‖G ξ‖) ≤ A.card := by
    apply hu.trans
    rw [show (∫ ξ in Set.Icc t (t+1), ‖F ξ‖^2) = (A.card:ℝ) from energy_indicator A t]
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_balanced A hx hA t))
      (Real.sqrt_nonneg _)).trans_eq
    rw [Real.mul_self_sqrt (by positivity)]
  apply le_trans (b:=∫ ξ in S, ‖F ξ‖ * ‖G ξ‖ * B)
  · apply norm_integral_le_of_norm_le (hi.mono_set hsub)
    apply (ae_restrict_iff' hs).mpr
    filter_upwards with ξ hξ
    rw [trilinear,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hsmall ξ hξ) (by positivity)
  · apply (setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun x => by change 0 ≤ ‖F x‖ * ‖G x‖ * B; positivity)
      (Filter.Eventually.of_forall hsub)).trans
    rw [integral_mul_const]
    apply (mul_le_mul_of_nonneg_right hm hb).trans_eq
    have he : density A X * X = A.card := div_mul_cancel₀ _ hx.ne'
    rw [← he]
    unfold B
    ring

theorem equation_10_11 {A : Finset ℤ} {X t : ℝ} (hx : 0 < X) (hA : A ⊆ box X)
    {g : ℝ → ℂ} (hg : Continuous g) {S : Set ℝ} (hs : MeasurableSet S)
    (hsub : S ⊆ Set.Icc t (t+1))
    (hsmall : ∀ ξ ∈ Set.Icc t (t+1) \ S, ‖g ξ‖ ≤ density A X/512*X)
    (hlarge : density A X^2*X^2/256 ≤
      ‖∫ ξ in Set.Icc t (t+1), trilinear A X g ξ‖) :
    density A X^2*X^2/512 ≤ ‖∫ ξ in S, trilinear A X g ξ‖ := by
  have hi : IntegrableOn (trilinear A X g) (Set.Icc t (t+1)) := (continuous_trilinear A X hg).integrableOn_Icc (a:=t) (b:=t+1)
  have hm := minor_mass hx hA (measurableSet_Icc.diff hs) Set.sdiff_subset hsmall
  rw [setIntegral_sdiff hs hi hsub] at hm
  linarith [norm_le_norm_sub_add (∫ ξ in Set.Icc t (t+1), trilinear A X g ξ)
    (∫ ξ in S, trilinear A X g ξ)]

end GroupIntersective
