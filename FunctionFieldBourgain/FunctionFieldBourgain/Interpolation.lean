import FunctionFieldBourgain.Cover
import FunctionFieldBourgain.Equivalent
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Appendix A. The (1,1)–(∞,∞) case of Marcinkiewicz interpolation.
Split at height t, apply weak type to the large part, and integrate in t. -/
noncomputable section
namespace FunctionFieldBourgain.NestedBoxes
open Finset MeasureTheory
open scoped ENNReal Classical
variable {G : Type*} [AddCommGroup G] (b : NestedBoxes G)

theorem strong_inf (H : ℕ) (f : G → ℝ≥0∞) {C} (h : ∀ x, f x ≤ C) (x) :
    b.maximalAvg H f x ≤ C := by
  refine iSup₂_le fun n _ => ?_
  have hc : ((b.coset n x).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x,b.self_coset _ _⟩).ne'
  apply (ENNReal.div_le_iff hc (by finiteness)).mpr
  apply (sum_le_sum fun y (_ : y ∈ b.coset n x) => h y).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem split (H : ℕ) (f g : G → ℝ≥0∞) {t} (h : ∀ x, f x ≤ t + g x) (x) :
    b.maximalAvg H f x ≤ t + b.maximalAvg H g x := by
  refine iSup₂_le fun n hn => ?_
  have hc : ((b.coset n x).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x,b.self_coset _ _⟩).ne'
  apply le_trans _ (add_le_add_right (le_iSup₂_of_le n hn (le_refl (b.avg g n x))) t)
  unfold avg
  apply (ENNReal.div_le_iff hc (by finiteness)).mpr
  rw [add_mul,ENNReal.div_mul_cancel hc (by finiteness)]
  apply (sum_le_sum fun y (_ : y ∈ b.coset n x) => h y).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]

private def lo (a : ℝ≥0∞) := (Set.Ioo (a.toReal/4) (a.toReal/2)).indicator
    (fun _ => ENNReal.ofReal (a.toReal/4))

private def hi (a : ℝ≥0∞) := (Set.Ioo 0 a.toReal).indicator (fun _ => a)

private theorem int_lo {a : ℝ≥0∞} (ha : a ≠ ∞) :
    16 * (∫⁻ t, lo a t) = a^2 := by
  unfold lo
  rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo,
    show a.toReal/2 - a.toReal/4 = a.toReal/4 by ring,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal ha]
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg,← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  have h : (16:ℝ≥0∞) = ENNReal.ofReal 16 := by norm_num
  rw [h,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem int_hi {a : ℝ≥0∞} (ha : a ≠ ∞) :
    (∫⁻ t, hi a t) = a^2 := by
  unfold hi
  rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo,sub_zero,
    ENNReal.ofReal_toReal ha,sq]

private theorem dist_estimate (H : ℕ) (f : G → ℝ≥0∞)
    (hf : ∀ x, f x ≠ ∞) (hm : ∀ x, b.maximalAvg H f x ≠ ∞) (t : ℝ) :
    (∑' x, lo (b.maximalAvg H f x) t) ≤ ∑' x, hi (f x) t := by
  by_cases ht : 0 < t
  · let g (x) := hi (f x) t
    have he (x) : f x ≤ ENNReal.ofReal t + g x := by
      by_cases hl : t < (f x).toReal
      · rw [show g x = f x from Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht,hl⟩) _]
        exact le_add_self
      · exact le_self_add.trans' (by
          simpa only [ENNReal.ofReal_toReal (hf x)] using ENNReal.ofReal_le_ofReal (le_of_not_gt hl))
    apply le_trans _ (b.weak H g (ENNReal.ofReal t))
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    unfold lo
    rw [Set.indicator_apply]
    split
    · rename_i h
      obtain ⟨hl,hr⟩ := Set.mem_Ioo.mp h
      have h₂ : ENNReal.ofReal t + ENNReal.ofReal t < b.maximalAvg H f x := by
        rw [← ENNReal.ofReal_add ht.le ht.le,ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hm x)]
        linarith
      have hv : ENNReal.ofReal t < b.maximalAvg H g x := by
        by_contra! hu
        exact (h₂.not_ge ((b.split H f g he x).trans (add_le_add_right hu _)))
      rw [if_pos hv,mul_one]
      exact ENNReal.ofReal_le_ofReal hl.le
    · exact bot_le
  · have hz (x) : lo (b.maximalAvg H f x) t = 0 :=
      Set.indicator_of_notMem (fun h => ht ((show 0 ≤ (b.maximalAvg H f x).toReal / 4 from
        by positivity).trans_lt h.1)) _
    simp only [hz, tsum_zero,zero_le]

theorem strong_two [Countable G] (H : ℕ) (f : G → ℝ≥0∞) :
    ∑' x, b.maximalAvg H f x ^ 2 ≤ 16 * ∑' x, f x ^ 2 := by
  by_cases ht : ∑' x, f x ^ 2 = ∞
  · rw [ht,ENNReal.mul_top (by norm_num)]
    exact le_top
  have hc (x) : f x ≤ sqrtE (∑' y, f y ^ 2) := by
    conv_lhs => rw [← sqrtE_sq (f x)]
    exact sqrtE_mono (ENNReal.le_tsum x)
  have hs : sqrtE (∑' y, f y ^ 2) < ∞ := by
    unfold sqrtE
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht
  have hf (x) := ((hc x).trans_lt hs).ne
  have hm (x) := ((b.strong_inf H f hc x).trans_lt hs).ne
  have h := lintegral_mono (μ:=volume) (b.dist_estimate H f hf hm)
  have lomeas (x) : AEMeasurable (lo (b.maximalAvg H f x)) volume :=
    (measurable_const.indicator measurableSet_Ioo).aemeasurable
  have himeas (x) : AEMeasurable (hi (f x)) volume :=
    (measurable_const.indicator measurableSet_Ioo).aemeasurable
  rw [lintegral_tsum lomeas,lintegral_tsum himeas] at h
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ≥0∞) ≤ 16 by norm_num)
  rw [← ENNReal.tsum_mul_left] at hh
  simp_rw [int_lo (hm _),int_hi (hf _)] at hh
  exact hh

end FunctionFieldBourgain.NestedBoxes
