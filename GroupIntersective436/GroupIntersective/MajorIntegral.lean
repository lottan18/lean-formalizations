import GroupIntersective.MajorClass

/-! Substitution u=f(t)/X and equation (9.6). -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
namespace GroupIntersective

theorem mainIntegral_change {w : ℝ → ℝ} (hw : SmoothWeight w) (f : ℤ[X])
    {X Y : ℝ} (hx : 0 < X) (hy : 1 ≤ Y) (he : evalR f Y = X) (θ : ℝ) :
    ‖mainIntegral f (smoothFactor w f X θ) 1 Y - (X:ℂ)*transform w (θ*X)‖ ≤ |evalR f 1| := by
  let F := fun x => evalR f x / X
  let D := fun x => evalR f.derivative x / X
  let G := fun x => (w x:ℂ)*e (-(θ*X)*x)
  have hc : Continuous G := (Complex.continuous_ofReal.comp hw.smooth.continuous).mul
    (continuous_e.comp (continuous_const.mul continuous_id'))
  have hd : ∀ x ∈ Set.uIcc 1 Y, HasDerivAt F (D x) x :=
    fun x _ => (f.hasDerivAt_aeval x).div_const X
  have hdc : Continuous D := (continuous_evalR _).div_const _
  have hsubst : mainIntegral f (smoothFactor w f X θ) 1 Y =
      (X:ℂ) * ∫ u in F 1..1, G u := by
    have ht := intervalIntegral.integral_deriv_smul_comp hd hdc.continuousOn hc
    have hf : F Y = 1 := by unfold F; rw [he,div_self hx.ne']
    rw [hf] at ht
    rw [mainIntegral,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy,
      ← ht,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    have hp : -(θ*X)*(evalR f x / X) = -θ * evalR f x := by field_simp
    simp only [D,G,F,Function.comp_apply,Complex.real_smul,Complex.ofReal_div,hp,smoothFactor]
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  have ht : transform w (θ*X) = ∫ x in (0:ℝ)..1, G x := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : w x = 0 := by_contra fun h => hx (hw.support h)
    simp [G,hz]
  rw [hsubst,ht,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (F 1)) (hc.intervalIntegrable (F 1) 1),
    mul_add,sub_add_cancel_right, norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have hg (x : ℝ) (_ : x ∈ Set.uIoc 0 (F 1)) : ‖G x‖ ≤ 1 := by
    rw [show G x = (w x:ℂ)*_ by rfl,norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hw.range _).1]
    exact (hw.range _).2
  apply (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const hg) hx.le).trans_eq
  unfold F
  rw [sub_zero,abs_div,abs_of_pos hx,one_mul,mul_div_cancel₀ _ hx.ne']

theorem mainFactor_bounds {f : ℤ[X]} (hf : 2 ≤ f.natDegree) (U : ℝ) (Q : ℕ) :
    0 < mainFactor f U Q ∧ mainFactor f U Q ≤ 1 := by
  have hp : ∀ p ∈ sievePrimes f U Q, 0 < localFactor f p :=
    fun _ h => localFactor_pos hf (mem_smallPrimes.mp (mem_filter.mp h).1).1
  exact ⟨prod_pos hp,prod_le_one₀ (fun p h => (hp p h).le) (fun p _ => localFactor_le_one _ _)⟩

def classMain (w : ℝ → ℝ) (f : ℤ[X]) (Q : ℕ) (U X θ : ℝ) : ℂ :=
  ((mainFactor f U Q / Q:ℝ):ℂ)*((X:ℂ)*transform w (θ*X))

theorem equation_9_6 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ Q R : ℕ) (X Y H U θ : ℝ) (b : ℤ), 0 < ℓ →
      0 < Q → 2 ≤ Y → 0 < H → (R:ℝ)*H = Y-1 → 1+|θ| *X ≤ R → 3 ≤ U →
      sieveC * log U * log (log U) ≤ log (H/Q) →
      let f := auxiliary hi ℓ
      let G := smoothFactor w f X θ
      evalR f Y = X → Complete f U Q → Wq f U Q b →
      ‖classSum f (allowed f U Q b) G 1 Y - classMain w f Q U X θ‖ ≤
        K*(X*arcError U (H/Q)+(ℓ:ℝ)^(h.natDegree-1))/Q := by
  obtain ⟨A,hA',hbound⟩ := equation_9_5 hi hk hs hw hA
  let C := (h.natDegree+1:ℝ)*coefficientConstant h
  have hc : 0 ≤ C := mul_nonneg (by positivity) (by exact_mod_cast coefficientConstant_nonneg h)
  refine ⟨A+C,by positivity,?_⟩
  intro ℓ Q R X Y H U θ b hℓ hQ hY hH hRH hR hU hl f G he hcomp hgood
  have hx : 0 < X := he ▸ (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).1
  have hh := hbound ℓ Q R X Y H U θ b hℓ hQ hY hH hRH hR hU hl he hcomp hgood
  have hp := mainFactor_bounds (show 2 ≤ f.natDegree by unfold f; rwa [auxiliary_degree hi hℓ]) U Q
  have hf : |evalR f 1| ≤ C*(ℓ:ℝ)^(h.natDegree-1) := by
    rw [show evalR f 1 = ((f.eval 1:ℤ):ℝ) by simpa using evalR_int f 1]
    unfold C f
    exact_mod_cast auxiliary_one_bound hi (by omega) hℓ
  have hq : 0 < (Q:ℝ) := by positivity
  have ht := (mainIntegral_change hw f hx (by linarith : 1 ≤ Y) he θ).trans hf
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (((mainFactor f U Q/Q:ℝ):ℂ)*mainIntegral f G 1 Y) _).trans ?_
  rw [classMain,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hp.1 hq)]
  refine (add_le_add hh (mul_le_mul
    (div_le_div_of_nonneg_right hp.2 hq.le) ht (norm_nonneg _) (by positivity))).trans ?_
  have hpos : 0 < arcError U (H/Q) := exp_pos _
  field_simp
  nlinarith [show 0 ≤ C*(X*arcError U (H/Q)) by positivity,
    show 0 ≤ A*(ℓ:ℝ)^(h.natDegree-1) by positivity]

end GroupIntersective
