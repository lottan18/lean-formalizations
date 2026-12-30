import GroupIntersective.Replacement

/-! Equation (10.17), separation of the sieve remainder by Parseval,
and division into the translated intervals in the second case. -/
noncomputable section
open Real Finset Polynomial Filter GroupIntersective.Sieve MeasureTheory
namespace GroupIntersective

theorem equation_10_17 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w)
    {ε C : ℝ} (he : 0 < ε) (hC : 1 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y : ℝ) (A : Finset ℤ), 0 < ℓ → 2 ≤ Y →
      evalR (auxiliary hi ℓ) Y = X → A ⊆ box X →
      let α := density A X
      let D := arcCount ε C α
      let τ := arcRadius C α X
      let g := weightHat w (auxiliary hi ℓ) (sieveCutoff X) X Y
      exp (-F ε X) ≤ α → α ≤ 2/3 →
      α^2*X^2/1024 ≤ ‖∫ ξ in away D τ, trilinear A X g ξ‖ →
      α^2*X^2/2048 ≤ ∫ ξ in away D τ, ‖indicatorHat A ξ‖^2 * ‖g ξ‖ := by
  filter_upwards [eventually_gt_atTop 0,arc_parameters he hC hk,replacement_loss hi hk he hC]
    with X hx harc hrep
  intro ℓ Y A hℓ hy hxy hA α D τ g hl hu hbig
  have hn : Narrow D τ := (harc α hl hu).1
  have hbound := replace_balanced hx hA hn (show Continuous g by unfold g; fun_prop)
  have ha := (exp_pos _).trans_le hl
  have hD := hn.hD
  have hD0 : 0 < D := by linarith
  have hb : α*D * (Real.sqrt (α*X) * Real.sqrt (∫ ξ in period τ, ‖g ξ‖^2)) ≤
      α^2*X^2/2048 := by
    refine le_trans ?_ (hrep ℓ Y α hℓ hy hl)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (weight_energy_le hi hs hℓ hw hy hxy _)) (by positivity)) (by positivity)
  have ht := hbig.trans hbound
  linarith only [ht,hb]

theorem away_remainder {A : Finset ℤ} {X D τ : ℝ}
    (hx : 0 < X) (hn : Narrow D τ) {g : ℝ → ℂ} (hg : Continuous g)
    (hbig : density A X^2*X^2/2048 ≤ ∫ ξ in away D τ, ‖indicatorHat A ξ‖^2 * ‖g ξ‖) :
    density A X^2*X^2/4096 ≤ ∫ ξ in away D τ, ‖indicatorHat A ξ‖^2 *
      (‖g ξ‖ - density A X*X/4096) := by
  let α := density A X
  have hα : 0 ≤ α := by unfold α density; positivity
  have hsub : away D τ ⊆ period τ := fun ξ hx => hn.subset (Or.inr hx)
  have hfi : IntegrableOn (fun x => ‖indicatorHat A x‖^2) (period τ) :=
    ((continuous_indicatorHat _).norm.pow 2).integrableOn_Icc
  have hb : (∫ x in away D τ, ‖indicatorHat A x‖^2) ≤ ∫ x in period τ, ‖indicatorHat A x‖^2 := setIntegral_mono_set hfi
    (Eventually.of_forall (fun x => sq_nonneg _)) (Eventually.of_forall hsub)
  rw [period,energy_indicator,← (show α*X = A.card from div_mul_cancel₀ _ hx.ne')] at hb
  have hgi : IntegrableOn (fun x => ‖indicatorHat A x‖^2 * ‖g x‖) (period τ) :=
    (((continuous_indicatorHat _).norm.pow 2).mul hg.norm).integrableOn_Icc
  simp_rw [mul_sub]
  rw [integral_sub (hgi.mono_set hsub) ((hfi.mono_set hsub).mul_const _),integral_mul_const]
  unfold α at hb hα
  linarith only [hbig,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ density A X*X/4096 by positivity)]

def point (p : ℕ × ℕ) := (p.2:ℝ)/p.1

theorem split_away {D τ : ℝ} (hn : Narrow D τ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ ξ in away D τ, f ξ) =
      ∫ η in Set.Icc (-τ) τ, ∑ p ∈ fractions D, f (point p + η) := by
  rw [away,integral_biUnion_finset _ (s:=fractionArc τ) (fun i _ => measurableSet_Icc)
    hn.disjoint (fun _ _ => hf.integrableOn_Icc),
    integral_finsetSum (fractions D) (f:=fun p η => f (point p + η))
      (fun _ _ => Continuous.integrableOn_Icc (by fun_prop))]
  apply sum_congr rfl
  intro p _
  have ht := hn.ht
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -τ ≤ τ),
    intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_of_le (by linarith : point p + -τ ≤ point p + τ),
    ← integral_Icc_eq_integral_Ioc]
  rfl

def frequencyMass (ε D : ℝ) (A : Finset ℤ) (ξ : ℝ) :=
  ∑ p ∈ fractions D, qDecay 2 ε p.1 * ‖indicatorHat A (point p + ξ)‖^2

def massConstant (K : ℝ) := 1/(8192*K*envelopeMass)

theorem massConstant_pos {K : ℝ} (hk : 0 < K) : 0 < massConstant K :=
  by have := envelopeMass_pos; unfold massConstant; positivity

theorem weighted_frequency {A : Finset ℤ} {X D τ ε K : ℝ}
    (hx : 0 < X) (ha : 0 < density A X) (hn : Narrow D τ) (hk : 0 < K)
    {g : ℝ → ℂ} (hg : Continuous g)
    (hloc : ∀ p ∈ fractions D, ∀ ξ : ℝ, |ξ| ≤ τ →
      ‖g (point p + ξ)‖ ≤ K*(X*bumpDecay ξ X*qDecay 2 ε p.1) + density A X*X/4096)
    (hbig : density A X^2*X^2/2048 ≤ ∫ ξ in away D τ, ‖indicatorHat A ξ‖^2 * ‖g ξ‖) :
    ∃ ξ : ℝ, |ξ| ≤ τ ∧ massConstant K*density A X^2*X^2 ≤ frequencyMass ε D A ξ := by
  let α := density A X
  let f := fun ξ => ‖indicatorHat A ξ‖^2 * (‖g ξ‖ - α*X/4096)
  let T := massConstant K * α^2 * X^2
  have hf : Continuous f := by unfold f; fun_prop
  have hm := away_remainder hx hn hg hbig
  rw [split_away hn hf] at hm
  by_contra! hs
  have hu (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-τ) τ) :
      ∑ p ∈ fractions D, f (point p + ξ) ≤ K*T*(X*bumpDecay ξ X) := by
    have hb : 0 < bumpDecay ξ X := exp_pos _
    calc
      _ ≤ ∑ p ∈ fractions D, (qDecay 2 ε p.1 * ‖indicatorHat A (point p+ξ)‖^2) *
          (K*(X*bumpDecay ξ X)) := by
        apply sum_le_sum
        intro p hp
        exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
          (hloc p hp ξ (abs_le.mpr hξ))) (sq_nonneg _)).trans_eq (by ring)
      _ ≤ T*(K*(X*bumpDecay ξ X)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hs ξ (abs_le.mpr hξ)).le (by positivity)
      _ = _ := by ring
  have hc : Continuous (fun ξ => ∑ p ∈ fractions D, f (point p+ξ)) := by fun_prop
  have hd : Continuous (fun ξ => K*T*(X*bumpDecay ξ X)) :=
    continuous_const.mul (continuous_const.mul (continuous_bumpDecay _))
  have ht := hm.trans (setIntegral_mono_on hc.integrableOn_Icc hd.integrableOn_Icc
    measurableSet_Icc hu)
  rw [integral_const_mul] at ht
  have hE := envelopeMass_pos
  have hT : 0 < T := by unfold T α massConstant; positivity
  have hh := ht.trans (mul_le_mul_of_nonneg_left (envelope_integral hn.ht hx) (by positivity))
  rw [show K*T*envelopeMass = density A X^2*X^2/8192 by unfold T α massConstant; field_simp] at hh
  linarith [show 0 < density A X^2*X^2 by positivity]

end GroupIntersective
