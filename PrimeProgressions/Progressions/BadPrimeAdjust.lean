import Progressions.BadPrimeKernel

/-! Uniform truncation at R^(log R). The truncation error is controlled
by a constant times log R divided by the square root of R. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open Filter
open scoped Topology
variable {R ρ u : ℝ}

theorem tailAdjust_bound (hR : 1 < R) (v : ℝ × ℝ) :
    ‖tailAdjust R v - 1‖+1 ≤ exp (10 * (log R / R ^ (1/2:ℝ))) := by
  have hp := zero_lt_one.trans hR
  have hl := log_pos hR
  have ht := truncate_zeta (one_div_pos.mpr hl) (z_re R v.1).ge (z_re R v.2).ge
    (by positivity : 0 < R ^ log R)
  apply ht.trans_eq
  rw [← Real.rpow_mul hp.le,show log R * (-(1/log R)/2) = -(1/2:ℝ) by field_simp,
    Real.rpow_neg hp.le]
  congr 1
  field_simp
  ring

theorem tail_estimate :
    Tendsto (fun R : ℝ => exp (10 * (log R / R ^ (1/2:ℝ)))) atTop (𝓝 1) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).const_mul 10
  have he := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [mul_zero,exp_zero] at he
  exact he

theorem tailAdjust_limit (v : ℝ × ℝ) :
    Tendsto (fun R : ℝ => tailAdjust R v) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := tail_estimate.sub_const 1
  rw [sub_self] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_gt_atTop 1] with R hR
  exact le_sub_iff_add_le.mpr (tailAdjust_bound hR v)

theorem tailAdjust_two : ∀ᶠ R : ℝ in atTop, ∀ v : ℝ × ℝ, ‖tailAdjust R v‖ ≤ 2 := by
  filter_upwards [eventually_gt_atTop 1,tail_estimate.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ)<2))] with R hR ht
  intro v
  have hh := norm_sub_norm_le (tailAdjust R v) 1
  rw [norm_one] at hh
  linarith [(tailAdjust_bound hR v).trans ht.le]

theorem core_scale_large (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) :
    Tendsto (fun X : ℕ => (size ρ X : ℝ)^u) atTop atTop :=
  (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop.comp (size_large hρ hρ'))

theorem window_available (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, 1 < (size ρ X : ℝ)^u ∧
      (level ρ X : ℝ) ≤ ((size ρ X : ℝ)^u)^log ((size ρ X : ℝ)^u) := by
  have hsize := size_large hρ hρ'
  have hR := core_scale_large hρ hρ' hu
  filter_upwards [hR.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hR).eventually (eventually_ge_atTop 1),
    size_sq hρ hρ',eventually_gt_atTop 1,
    hsize.eventually (log_small 1 hu (by norm_num : (0:ℝ)<1/2)),
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_gt_atTop 1)] with X hr hl hs hx hb hh
  refine ⟨hr,?_⟩
  change 1 < log (log X) at hh
  have hd : (level ρ X : ℝ) ≤ log X := by
    have ht := log_pos hh
    exact (Nat.floor_le (mul_pos hρ ht).le).trans
      ((mul_le_of_le_one_left ht.le hρ').trans ((log_le_self (by linarith)).trans
        (log_le_self (log_nonneg (by exact_mod_cast hx.le)))))
  apply (hd.trans (size_log hx hs)).trans
  apply le_trans _ (Real.self_le_rpow_of_one_le hr.le hl)
  rw [pow_one] at hb
  linarith

theorem windowCore_continuous (hR : 1 < R) (w : ℕ) : Continuous (windowCore w R) := by
  apply continuous_const.mul
  apply continuous_finsetProd
  intro p hp
  have hpr := (BadPrime.mem_window.mp hp).1
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  have hx : Continuous (fun v : ℝ × ℝ => shiftPower p (z R v.1)) :=
    (show Continuous (fun v : ℝ × ℝ => -z R v.1) by unfold z freq; fun_prop).const_cpow (Or.inl hn)
  have hy : Continuous (fun v : ℝ × ℝ => shiftPower p (z R v.2)) :=
    (show Continuous (fun v : ℝ × ℝ => -z R v.2) by unfold z freq; fun_prop).const_cpow (Or.inl hn)
  exact ((continuous_const.sub (hx.div_const _)).mul
    (continuous_const.sub (hy.div_const _))).div
      (continuous_const.sub ((hx.mul hy).div_const _))
      (fun v => eulerDen_ne hpr (norm_ac (norm_shift_le hpr.pos hR v.1)
        (norm_shift_le hpr.pos hR v.2)))

end Progressions.Selberg
