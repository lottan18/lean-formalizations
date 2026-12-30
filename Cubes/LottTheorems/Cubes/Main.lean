import LottTheorems.Cubes.MajorEstimate
import LottTheorems.Cubes.RationalWeight
import LottTheorems.Cubes.MinorArcBound
import LottTheorems.Cubes.Corollary
import Mathlib.Data.ZMod.Units

namespace LottTheorems.Cubes

private theorem rat_numerator_unit (r : ℚ) : IsUnit (r.num : ZMod r.den) := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime r.num r.den).2
  apply Int.isCoprime_iff_nat_coprime.mpr
  simpa only [Int.natAbs_natCast] using r.reduced.symm

theorem rationalEstimate_proved : RationalEstimate := by
  intro δ hδ
  obtain ⟨C,hC,h⟩ := rationalFactor_lower_bound δ hδ
  refine ⟨C,hC,?_⟩
  intro R hR r
  let _ : NeZero r.den := ⟨r.pos.ne'⟩
  simpa [rationalFactorAt, mul_comm C R⁻¹] using h r.den (r.num : ZMod r.den) (rat_numerator_unit r) R hR

/-- Theorem 1.1 of Fan, Lott, Magyar, Matolcsi and Ruzsa, arXiv:2611.05267v2. -/
theorem witnessEstimate : WitnessEstimate :=
  witnessEstimate_of_circleMethodEstimates (circleMethodEstimates_of_explicit
    rationalEstimate_proved majorEstimate_proved (fun _ hδ ↦ minorArc_bound hδ))

/-- Corollary 1.2, for every N≥1 and every ε>0. -/
theorem differenceEstimate : DifferenceEstimate :=
  differenceEstimate_of_witnessEstimate witnessEstimate

end LottTheorems.Cubes
