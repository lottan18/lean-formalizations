import GroupIntersective.WeightEnergy

/-! Replacement of the balanced function on the arcs away from zero.
The loss in (10.16) is absorbed uniformly using the lower bound on α. -/
noncomputable section
open Real Finset Polynomial Filter GroupIntersective.Sieve MeasureTheory
namespace GroupIntersective

theorem replace_balanced {A : Finset ℤ} {X D τ : ℝ} {g : ℝ → ℂ}
    (hx : 0 < X) (hA : A ⊆ box X) (hn : Narrow D τ) (hg : Continuous g) :
    let α := density A X
    ‖∫ ξ in away D τ, trilinear A X g ξ‖ ≤
       (∫ ξ in away D τ, ‖indicatorHat A ξ‖^2 * ‖g ξ‖) +
       α*D * (Real.sqrt (α*X) * Real.sqrt (∫ ξ in period τ, ‖g ξ‖^2)) := by
  intro α
  let f := indicatorHat A
  let B := fun ξ => f ξ * f (-ξ) * g ξ
  have hα : 0 ≤ α := by unfold α density; positivity
  have hD := hn.hD
  have hD0 : 0 < D := by linarith
  have hf : Continuous f := continuous_indicatorHat _
  have hb : Continuous B := by unfold B; fun_prop
  have hsub : away D τ ⊆ period τ := fun ξ hx => hn.subset (Or.inr hx)
  have hi : IntegrableOn B (away D τ) :=
    (hb.integrableOn_Icc (a:=-(2*τ)) (b:=-(2*τ)+1)).mono_set hsub
  have ht : IntegrableOn (trilinear A X g) (away D τ) :=
    ((continuous_trilinear _ _ hg).integrableOn_Icc (a:=-(2*τ)) (b:=-(2*τ)+1)).mono_set hsub
  have hp : IntegrableOn (fun x => α*D*(‖f x‖ * ‖g x‖)) (period τ) :=
    (continuous_const.mul (hf.norm.mul hg.norm)).integrableOn_Icc
  apply le_trans (norm_le_norm_sub_add _ (∫ ξ in away D τ, B ξ))
  rw [add_comm,← integral_sub ht hi]
  apply add_le_add
  · apply le_trans (norm_integral_le_integral_norm _)
    simp only [B,f,norm_mul,indicatorHat_neg,Complex.norm_conj,sq]
    exact le_rfl
  apply le_trans (b:=∫ ξ in away D τ, α*D*(‖f ξ‖ * ‖g ξ‖))
  · apply norm_integral_le_of_norm_le (hp.mono_set hsub)
    apply (ae_restrict_iff' (away_measurable _ _)).mpr
    filter_upwards with ξ hξ
    unfold B trilinear f
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,mul_comm ‖indicatorHat A ξ‖,mul_assoc]
    exact mul_le_mul_of_nonneg_right (equation_10_16 hx hA hn hξ) (by positivity)
  apply (setIntegral_mono_set hp
    (Eventually.of_forall fun x => by change 0 ≤ α*D*(‖f x‖ * ‖g x‖); positivity)
    (Eventually.of_forall hsub)).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : α*X = A.card := div_mul_cancel₀ _ hx.ne'
  have hcs := integral_CS hf hg (-(2*τ)) (-(2*τ)+1)
  rw [he,← energy_indicator A (-(2*τ))]
  exact hcs

theorem replacement_size {X Y α D J B : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 < α) (h : (2*2048^2*B^2)*D^2*J^2*α⁻¹ ≤ X*Y) :
    α*D*(Real.sqrt (α*X) * Real.sqrt (2*J^2*(Y*(B*(X/Y))^2))) ≤ α^2*X^2/2048 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (Real.sqrt _) _,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have h' := (inv_mul_le_iff₀ ha).mp (by rw [mul_comm]; exact h :
    α⁻¹*((2*2048^2*B^2)*D^2*J^2) ≤ X*Y)
  field_simp
  linarith

theorem replacement_loss {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    {ε C : ℝ} (he : 0 < ε) (hC : 1 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y α : ℝ), 0 < ℓ → 2 ≤ Y → exp (-F ε X) ≤ α →
      let D := arcCount ε C α
      let V := J (auxiliary hi ℓ) (sieveCutoff X)
      let B := 4*(h.natDegree:ℝ)^2
      α*D*(Real.sqrt (α*X) * Real.sqrt (2*V^2*(Y*(B*(X/Y))^2))) ≤ α^2*X^2/2048 := by
  let B := 4*(h.natDegree:ℝ)^2
  obtain ⟨A,hA,hbound⟩ := J_le hi hk
  have hslow := (((Subpower.const (by positivity : 0 ≤ (2:ℝ)*2048^2*B^2)).mul
    ((Subpower.weyl he).pow 2)).mul (((Subpower.const hA.le).mul
    (Subpower.log.pow (h.natDegree-1))).pow 2)).mul (Subpower.weyl he)
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    sharp_small he (show 0 < 2+ε by positivity) (show 0 < C by linarith),
    sharp_small he one_pos one_pos,hslow 1 one_pos] with X hx hl hd ha hs
  intro ℓ Y α hℓ hy hlo D V B'
  have hx0 : 0 < X := by linarith
  have hα := (exp_pos _).trans_le hlo
  have hv : 0 < V := J_pos (by rwa [auxiliary_degree hi hℓ]) _
  have hu := cutoff_le_weyl he hl
  have hD : D ≤ weylCutoff ε X := (hd α hlo).trans hu
  have hC' : 0 < C := by linarith
  have hD0 : 0 < D := by unfold D arcCount; positivity
  have hV : V ≤ A*(log X)^(h.natDegree-1) := hbound ℓ hℓ X hl
  have hα' : α⁻¹ ≤ weylCutoff ε X := by
    simpa only [one_mul,Real.rpow_neg hα.le,Real.rpow_one] using (ha α hlo).trans hu
  apply replacement_size hx0 (by linarith) hα
  have hs' := hs.2
  rw [Real.rpow_one] at hs'
  apply le_trans _ (hs'.trans (le_mul_of_one_le_right hx0.le (show 1 ≤ Y by linarith)))
  change 2*2048^2*B^2*D^2*V^2*α⁻¹ ≤ _
  gcongr

end GroupIntersective
