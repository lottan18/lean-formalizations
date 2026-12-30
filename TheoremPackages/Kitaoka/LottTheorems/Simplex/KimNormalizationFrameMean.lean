import LottTheorems.Simplex.KimNormalizationFrameSeries
import LottTheorems.Simplex.KimNormalizationFrameModulo
import LottTheorems.Simplex.KimNormalization
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Rank-one mean and the normalization of the first unfolding

The vector count has a pointwise asymptotic on every unimodular
lattice. The bound obtained by reduction modulo the radius permits
dominated convergence, since the mean of the count in the ball of
radius two is already finite. Comparing the two limits determines
the constant for primitive lines. -/

noncomputable section
open MeasureTheory Module Set Filter SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped Pointwise ENNReal Topology
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

theorem normalizedCount_integral (hn : 1 < n) (D : Domain n) (m : ℕ) :
    (∫⁻ x in D.set, normalizedCount m x ∂haarMeasure n) =
      haarMeasure n D.set * ENNReal.ofReal (1 / ((m:ℝ)+1)^n) +
        2 * (quotientIntegral D.set 1 1 * ENNReal.ofReal (kimZeta n)) := by
  unfold normalizedCount
  rw [lintegral_mul_const _ (measurable_vectorCount _),
    vectorCount_integral hn D (by positivity),add_mul,
    mul_assoc _ (ENNReal.ofReal (((m:ℝ)+1)^n)),← ENNReal.ofReal_mul (by positivity),
    mul_one_div_cancel (by positivity),ENNReal.ofReal_one,mul_one]

theorem normalizedCount_origin_limit (hn : 1 < n) (D : Domain n) :
    Tendsto (fun m : ℕ => haarMeasure n D.set * ENNReal.ofReal (1 / ((m:ℝ)+1)^n))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun m : ℕ => (1:ℝ)/((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hp := hq.pow n
  simp only [div_pow,one_pow,zero_pow (by omega : n ≠ 0)] at hp
  have he := ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp)
    (Or.inr D.finite)
  simpa only [Function.comp_apply,ENNReal.ofReal_zero,mul_zero] using he

theorem line_constant (hn : 1 < n) (D : Domain n) :
    2 * (quotientIntegral D.set 1 1 * ENNReal.ofReal (kimZeta n)) =
      ENNReal.ofReal (kimUnitBallVolume n) * haarMeasure n D.set := by
  have h := tendsto_lintegral_of_dominated_convergence
    (μ := (haarMeasure n).restrict D.set) (F := fun m x => normalizedCount m x)
    (f := fun _ => ENNReal.ofReal (kimUnitBallVolume n)) (vectorCount 2)
    measurable_normalizedCount (fun m => Eventually.of_forall fun x => normalizedCount_le x m)
    (vectorCount_integrable hn D) (Eventually.of_forall fun x => normalizedCount_limit (by omega) x)
  simp only [normalizedCount_integral hn D,setLIntegral_const] at h
  have h' := (normalizedCount_origin_limit hn D).add
    (tendsto_const_nhds (x := 2 * (quotientIntegral D.set 1 1 * ENNReal.ofReal (kimZeta n))))
  rw [zero_add] at h'
  exact tendsto_nhds_unique h' h

theorem line_coefficient (hn : 1 < n) :
    kimLatticeCoefficient n 1 * (2 * kimZeta n) = kimUnitBallVolume n := by
  have hn' : 0 < n := by omega
  have hz := kimZeta_pos hn'
  rw [kimLatticeCoefficient,Nat.choose_one_right,one_div,inv_mul_cancel₀ (by positivity),
    one_mul,Finset.Icc_self,Finset.prod_singleton,Nat.sub_add_cancel hn.le,
    kimZeta_one,kimUnitBallVolume_one,mul_one,div_mul_cancel₀ _ (by positivity)]

theorem line_mean_unit (hn : 1 < n) (D : Domain n) :
    quotientIntegral D.set 1 1 =
      haarMeasure n D.set * ENNReal.ofReal (kimLatticeCoefficient n 1) := by
  have hz := kimZeta_pos (by omega : 0 < n)
  have hp : 0 < ENNReal.ofReal (2 * kimZeta n) := ENNReal.ofReal_pos.mpr (by positivity)
  apply (ENNReal.mul_left_inj hp.ne' ENNReal.ofReal_ne_top).mp
  rw [mul_assoc (haarMeasure n D.set),← ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg _ _),
    line_coefficient hn,mul_comm (haarMeasure n D.set),← line_constant hn D,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
  exact mul_left_comm _ _ _

theorem line_mean (hn : 1 < n) (D : Domain n) (H : ℝ) (hH : 0 ≤ H) :
    quotientIntegral D.set 1 H =
      haarMeasure n D.set * ENNReal.ofReal (kimLatticeCoefficient n 1 * H^n) := by
  rw [(line_scale_finite hn D).2 H hH,line_mean_unit hn D,
    ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg _ _),mul_assoc]

end LottTheorems.Simplex.Kim
