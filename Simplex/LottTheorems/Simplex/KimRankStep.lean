import LottTheorems.Simplex.KimCovolume
import LottTheorems.Simplex.KimInsideEvaluation

/-! Recover the single-lattice mean by computing the measure of
flags of ranks 1 and b in the two possible orders. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {n b r s k : ℕ}

def Mean (D : Domain n) (b : ℕ) : Prop :=
  ∀ H : ℝ, 0 ≤ H → quotientIntegral D.set b H =
    haarMeasure n D.set * ENNReal.ofReal (kimLatticeCoefficient n b * H^n)

theorem Mean.unit {D : Domain n} (h : Mean D b) :
    quotientIntegral D.set b 1 =
    haarMeasure n D.set * ENNReal.ofReal (kimLatticeCoefficient n b) := by
  simpa only [one_pow,mul_one] using h 1 zero_le_one

theorem lines_first (hb : 1 < b) (hn : b < n) (D : Domain n)
    (hline : Mean D 1) (hlower : ∀ U : Domain (n-1), Mean U (b-1)) :
    (∫⁻ x in D.set, transportedFlagCount (inverseFrame x).toContinuousLinearMap 1 b 1 1
      ∂haarMeasure n) = haarMeasure n D.set * ENNReal.ofReal (kimTwoFlagCoefficient n 1 b) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
  have hs : 0 < s := by omega
  obtain ⟨U⟩ := exists_domain one_pos
  obtain ⟨V⟩ := exists_domain hs
  obtain ⟨c,_,_,h,_⟩ := both_orders one_pos hs
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hlower
  simpa only [one_pow,mul_one] using
    h.flag_mean (by omega : 0 < k) (by omega) D.measurable D.fundamental
      U.measurable U.fundamental V.measurable V.fundamental hline.unit (hlower V)
      zero_le_one zero_le_one

theorem rank_mean_step (hr : 1 < r) (hs : 0 < s) (D : Domain (r+s))
    (hline : Mean D 1) (hinner : ∀ U : Domain r, Mean U 1)
    (hlower : ∀ U : Domain (r+s-1), Mean U (r-1)) : Mean D r := by
  have hr' : 0 < r := by omega
  have hn : r < r+s := by omega
  obtain ⟨U⟩ := exists_domain hr'
  obtain ⟨V⟩ := exists_domain hs
  obtain ⟨c,_,_,h,g⟩ := both_orders hr' hs
  have hright := g.inside_mean h D.measurable D.fundamental U.measurable
    U.fundamental V.measurable V.fundamental (hinner U)
  have he := hright.symm.trans (lines_first hr hn D hline hlower)
  rw [line_flag_coefficient hr hn, mul_assoc (kimLatticeCoefficient (r+s) r),
    ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg _ _),← mul_assoc (haarMeasure _ _)] at he
  have hp : 0 < ((r+s:ℕ):ℝ) / ((r+s-1:ℕ):ℝ) * kimLatticeCoefficient r 1 := by
    have : 0 < r+s-1 := by omega
    exact mul_pos (by positivity) (kimLatticeCoefficient_pos hr' hr.le)
  have hq := (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp he
  intro H hH
  rw [h.scale D.measurable D.fundamental U.measurable U.fundamental V.measurable
    V.fundamental hH,hq,mul_assoc,ENNReal.ofReal_mul (kimLatticeCoefficient_nonneg _ _)]

end LottTheorems.Simplex.Kim
end
