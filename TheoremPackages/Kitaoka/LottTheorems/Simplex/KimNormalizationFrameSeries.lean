import LottTheorems.Simplex.KimNormalizationFrameMultiples
import LottTheorems.Simplex.KimNormalizationFrameEvaluation
import LottTheorems.Simplex.KimCovolume

/-! # The mean over all vectors

First unfold at rank one without evaluating its constant. Summing
over the multiples gives the zeta factor with the same power of the
radius. The origin contributes the volume of the domain. -/

noncomputable section
open MeasureTheory Module Set Filter SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped Pointwise ENNReal Topology
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

theorem line_scale_finite (hn : 1 < n) (D : Domain n) :
    quotientIntegral D.set 1 1 ≠ ∞ ∧
    ∀ H : ℝ, 0 ≤ H → quotientIntegral D.set 1 H =
      quotientIntegral D.set 1 1 * ENNReal.ofReal (H^n) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hs : 0 < s := by omega
  obtain ⟨A⟩ := exists_domain one_pos
  obtain ⟨B⟩ := exists_domain hs
  obtain ⟨c,_,hc,h,_⟩ := both_orders one_pos hs
  constructor
  · rw [h.single D.measurable D.fundamental A.measurable A.fundamental B.measurable
      B.fundamental zero_le_one]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc.ne A.finite) B.finite) ENNReal.ofReal_ne_top
  · intro H hH
    exact h.scale D.measurable D.fundamental A.measurable A.fundamental B.measurable B.fundamental hH

theorem line_zeta_series (hn : 1 < n) :
    (∑' m : ℕ, ENNReal.ofReal (1 / ((m:ℝ)+1)^n)) = ENNReal.ofReal (kimZeta n) := by
  have hs := Real.summable_one_div_nat_pow.mpr hn
  rw [kimZeta,if_neg hn.ne',ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero,zero_pow (by omega : n ≠ 0),div_zero,ENNReal.ofReal_zero,
    zero_add,Nat.cast_add,Nat.cast_one]

theorem line_multiple_integral (hn : 1 < n) (D : Domain n) {H : ℝ} (hH : 0 ≤ H) :
    (∑' m : ℕ, quotientIntegral D.set 1 (H / ((m:ℝ)+1))) =
      quotientIntegral D.set 1 1 * ENNReal.ofReal (kimZeta n) * ENNReal.ofReal (H^n) := by
  rw [← line_zeta_series hn,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro m
  rw [(line_scale_finite hn D).2 _ (by positivity),mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),div_pow,one_div_mul_eq_div]

set_option maxHeartbeats 520000 in
theorem vectorCount_integral (hn : 1 < n) (D : Domain n) {H : ℝ} (hH : 0 ≤ H) :
    (∫⁻ x in D.set, vectorCount H x ∂haarMeasure n) =
      haarMeasure n D.set + (2 * (quotientIntegral D.set 1 1 * ENNReal.ofReal (kimZeta n))) *
        ENNReal.ofReal (H^n) := by
  have hm (m : ℕ) :
      Measurable (fun x : RealSL n => quotientCount 1 (H / ((m:ℝ)+1)) x) :=
    by
      unfold quotientCount
      refine Measurable.tsum fun B => ?_
      exact Measurable.ite
        (measurableSet_le (continuous_kimHeight B.val).measurable measurable_const)
        measurable_const measurable_const
  simp_rw [fun x : RealSL n => vectorCount_multiples x hH]
  rw [lintegral_add_left measurable_const,setLIntegral_one,
    lintegral_const_mul' _ _ (by norm_num),lintegral_tsum (fun m => (hm m).aemeasurable)]
  change haarMeasure n D.set +
    2 * (∑' m : ℕ, quotientIntegral D.set 1 (H / ((m:ℝ)+1))) = _
  rw [line_multiple_integral hn D hH,← mul_assoc 2]

theorem vectorCount_integrable (hn : 1 < n) (D : Domain n) :
    (∫⁻ x in D.set, vectorCount 2 x ∂haarMeasure n) ≠ ∞ := by
  rw [vectorCount_integral hn D (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.add_ne_top.mpr ⟨D.finite,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top (line_scale_finite hn D).1 ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top⟩

end LottTheorems.Simplex.Kim
