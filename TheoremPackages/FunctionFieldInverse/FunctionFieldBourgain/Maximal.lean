import FunctionFieldBourgain.Convergence
import Mathlib.Algebra.Order.Chebyshev

/-! Conclusions (2) and (4) of the main theorem. Control the finite
maxima with one oscillation block, then apply dominated convergence. -/
noncomputable section
namespace FunctionFieldBourgain
open MeasureTheory Finset Filter Topology Polynomial
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ} {B : ℝ≥0∞}

theorem energy_lt {g : Ω → ℂ} : eLpNorm g 2 μ < ∞ ↔ energy μ g < ∞ := by
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  norm_num [energy, ENNReal.rpow_two]

theorem average_contraction {F G : Type*} [Field F] [Fintype F] [AddCommGroup G]
    (T : Action G μ) (P : F[X] → G) {g : Ω → ℂ} (hg : MemLp g 2 μ) (n : ℕ) :
    energy μ (T.average P g n) ≤ energy μ g := by
  let s := ball F n
  have hc : 0 < s.card := (ball_nonempty F n).card_pos
  have ht (x : Ω) : ‖T.average P g n x‖ₑ^2 ≤
      (s.card:ℝ≥0∞)⁻¹ * ∑ i ∈ s, ‖g (T.act (P i) x)‖ₑ^2 := by
    let w := fun i => g (T.act (P i) x)
    have hu : ‖T.average P g n x‖ ≤ (∑ i ∈ s, ‖w i‖)/s.card := by
      rw [Action.average,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,
        inv_pow,div_eq_inv_mul,show s.card = _ from card_ball (F:=F) n,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have h := (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans sum_div_card_sq_le_sum_sq_div_card
    have hh := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
      ENNReal.div_eq_inv_mul,ENNReal.ofReal_sum_of_nonneg (by intros; positivity)] at hh
    simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,w] using hh
  apply (lintegral_mono ht).trans
  rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [lintegral_finsetSum' s (f:=fun i x => ‖g (T.act (P i) x)‖ₑ^2) (fun i _ => (hg.comp_measurePreserving
    (T.mp (P i))).aemeasurable.enorm.pow_const 2)]
  simp_rw [T.lintegral_act _ (fun x => ‖g x‖ₑ^2),sum_const,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast hc.ne') (by finiteness),one_mul]
  exact le_rfl

theorem maximal_le (z : ℕ → ℂ) : maximal z ≤ 4 * (tailSq 1 z + ‖z 1‖ₑ^2) := by
  apply iSup₂_le
  intro n hn
  have ht : ‖z n-z 1‖ₑ^2 ≤ tailSq 1 z :=
    le_iSup_of_le n (le_iSup₂_of_le n (mem_Icc.mpr ⟨hn,by omega⟩) le_rfl)
  have he := enorm_sub_sq_le (z n-z 1) (-z 1)
  rw [sub_neg_eq_add,sub_add_cancel,enorm_neg] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add_left ht _) (by positivity))

theorem osc_maximal (hf : ∀ n, AEMeasurable (f n) μ) (ho : OscBound μ f B) :
    ∫⁻ x, maximal (fun n => f n x) ∂μ ≤ 4*(8*B + energy μ (f 1)) := by
  have ht : ∫⁻ x, tailSq 1 (fun n => f n x) ∂μ ≤ 8*B := by
    unfold tailSq
    rw [lintegral_iSup' (fun k => span_meas hf _ _)
      (Filter.Eventually.of_forall (fun x _ _ hab => span_mono _ _ (by omega)))]
    refine iSup_le fun k => ?_
    let τ : Times := ⟨fun j => 1+(k+1)*j,fun _ => by omega,strictMono_nat_of_lt_succ
      (fun i => by rw [Nat.mul_succ]; omega)⟩
    have hs := ho τ 1
    simp only [oscillation,sum_range_one,τ,mul_zero,mul_one,Nat.add_zero,Nat.zero_add,
      ← Nat.add_assoc] at hs
    apply (lintegral_mono (μ:=μ) (fun x => span_le_block 1 (1+k+1) (fun n => f n x))).trans
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  apply (lintegral_mono (μ:=μ) (fun x => maximal_le (fun n => f n x))).trans
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right' _ ((hf 1).enorm.pow_const _)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left ht _) (by positivity)

theorem norm_convergence_of_ae (hf : ∀ n, AEMeasurable (f n) μ)
    (hm : ∫⁻ x, maximal (fun n => f n x) ∂μ ≠ ∞)
    (ha : ∀ᵐ x ∂μ, ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c)) :
    ∃ g : Ω → ℂ, MemLp g 2 μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∧
      Tendsto (fun n => energy μ (fun x => f n x - g x)) atTop (𝓝 0) := by
  let g (x : Ω) := limUnder atTop (fun n => f n x)
  let M (x : Ω) := maximal (fun n => f n x)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    filter_upwards [ha] with x hx
    exact tendsto_nhds_limUnder hx
  have hg := aemeasurable_of_tendsto_metrizable_ae atTop hf hl
  have hn (n : ℕ) (hn : 0 < n) (x : Ω) : ‖f n x‖ₑ^2 ≤ M x := le_iSup₂_of_le n hn le_rfl
  have hd : ∀ᵐ x ∂μ, ‖g x‖ₑ^2 ≤ M x := by
    filter_upwards [hl] with x hx
    exact le_of_tendsto (ENNReal.Tendsto.pow (n:=2) hx.enorm) (by
      filter_upwards [eventually_gt_atTop 0] with n h using hn n h x)
  refine ⟨g,⟨hg.aestronglyMeasurable,energy_lt.mpr ((lintegral_mono_ae hd).trans_lt
    (lt_top_iff_ne_top.mpr hm))⟩,hl,?_⟩
  have hfin : ∫⁻ x, 8 * M x ∂μ ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hm
  have he : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖f n x - g x‖ₑ^2 ≤ 8*M x := by
    filter_upwards [eventually_gt_atTop 0] with n hn'
    filter_upwards [hd] with x hx
    apply (enorm_sub_sq_le _ _).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (hn n hn' x) hx)
      (by positivity : (0:ℝ≥0∞) ≤ 4)).trans_eq
    rw [← two_mul,← mul_assoc]
    norm_num
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => ‖f n x - g x‖ₑ^2) atTop (𝓝 0) := by
    filter_upwards [hl] with x hx
    simpa using ENNReal.Tendsto.pow (n:=2) (hx.sub_const (g x)).enorm
  simpa only [lintegral_zero,energy] using
    tendsto_lintegral_filter_of_dominated_convergence' (μ:=μ) (l:=atTop)
      (F:=fun n x => ‖f n x-g x‖ₑ^2) (f:=fun _ => 0)
      (fun x => 8*M x) (Eventually.of_forall fun n => ((hf n).sub hg).enorm.pow_const _)
        he hfin ht

end FunctionFieldBourgain
