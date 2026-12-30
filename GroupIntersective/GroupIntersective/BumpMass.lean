import GroupIntersective.ArcParameters

/-! Integrability of the bump bound, and the uniform central integral
used in the two alternatives following (10.11). -/
noncomputable section
open Real Polynomial Finset Filter MeasureTheory GroupIntersective.Sieve
namespace GroupIntersective

def envelope (x : ℝ) := exp (-Real.sqrt (|x|/2))

theorem envelope_integrable : Integrable envelope := by
  have hp : IntegrableOn envelope (Set.Ioi (0:ℝ)) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0)
      (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<(Real.sqrt 2)⁻¹ by positivity)).congr_fun _
        measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    dsimp only [envelope]
    rw [Real.rpow_zero,one_mul,abs_of_pos hx',Real.sqrt_div hx'.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
    ring_nf
  rw [← integrableOn_univ,← Set.Iio_union_Ici (a:=(0:ℝ)),integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def,abs_neg,Set.neg_preimage,Set.neg_Iio,neg_zero,envelope]

def envelopeMass := 1 + ∫ x, envelope x

theorem envelopeMass_pos : 0 < envelopeMass :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => (exp_pos _).le)

@[fun_prop]
theorem continuous_bumpDecay (X : ℝ) : Continuous (fun x => bumpDecay x X) := by
  unfold bumpDecay
  fun_prop

theorem envelope_integral {τ X : ℝ} (ht : 0 < τ) (hx : 0 < X) :
    (∫ x in Set.Icc (-τ) τ, X*bumpDecay x X) ≤ envelopeMass := by
  have he (x : ℝ) : bumpDecay x X = envelope (x*X) := by
    rw [bumpDecay,envelope,abs_mul,abs_of_pos hx]
  have hc : Continuous envelope := by unfold envelope; fun_prop
  have hd := intervalIntegral.integral_deriv_smul_comp
    (a:=-τ) (b:=τ) (f:=fun x => x*X) (f':=fun _ => X)
    (fun x _ => by simpa using (hasDerivAt_id' x).mul_const X) continuousOn_const hc
  simp only [Function.comp_apply,smul_eq_mul] at hd
  simp_rw [he]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -τ ≤ τ),
    hd,intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (by linarith : -τ ≤ τ) hx.le)]
  exact (setIntegral_le_integral envelope_integrable
    (Eventually.of_forall fun _ => (exp_pos _).le)).trans (le_add_of_nonneg_left zero_le_one)

theorem loss_cost {α : ℝ} (ha : 0 < α) (hu : α ≤ 2/3) : α*(loss α)^2 ≤ 2 := by
  have hl : 0 < loss α := (log_pos (by norm_num : (1:ℝ) < 3/2)).trans_le (loss_lower ha hu)
  have hh := pow_div_factorial_le_exp (loss α) hl.le 2
  rw [show exp (loss α) = 1/α by rw [loss,exp_log (by positivity)]] at hh
  norm_num [Nat.factorial] at hh
  have ht : (loss α)^2/2 ≤ 1/α := by simpa only [one_div] using hh
  linarith [(le_div_iff₀ ha).mp ht]

theorem central_integral {X α C K : ℝ} (hx : 0 < X) (ha : 0 < α)
    (hu : α ≤ 2/3) (hc : 0 < C) (hk : 0 < K)
    {g : ℝ → ℂ} (hb : ∀ ξ : ℝ, |ξ| ≤ arcRadius C α X →
      ‖g ξ‖ ≤ K*(X*bumpDecay ξ X) + α*X/4096) :
    let τ := arcRadius C α X
    (∫ ξ in Set.Icc (-τ) τ, ‖g ξ‖) ≤ K*envelopeMass+C := by
  intro τ
  have hl : 0 < loss α := (log_pos (by norm_num : (1:ℝ) < 3/2)).trans_le (loss_lower ha hu)
  have ht : 0 < τ := by unfold τ arcRadius; positivity
  have hcont : Continuous (fun ξ => K*(X*bumpDecay ξ X)) :=
    continuous_const.mul (continuous_const.mul (continuous_bumpDecay _))
  have hmaj : IntegrableOn (fun ξ => K*(X*bumpDecay ξ X) + α*X/4096) (Set.Icc (-τ) τ) :=
    (hcont.add continuous_const).integrableOn_Icc
  apply le_trans (b:=∫ ξ in Set.Icc (-τ) τ, K*(X*bumpDecay ξ X) + α*X/4096)
  · apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hmaj
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with ξ hξ
    rw [norm_norm]
    exact hb ξ (abs_le.mpr hξ)
  rw [integral_add hcont.integrableOn_Icc continuous_const.integrableOn_Icc,
    integral_const_mul,setIntegral_const,volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (envelope_integral ht hx) hk.le)
  unfold τ arcRadius
  field_simp
  linarith [loss_cost ha hu]

end GroupIntersective
