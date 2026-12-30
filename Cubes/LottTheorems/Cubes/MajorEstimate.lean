import LottTheorems.Cubes.ExplicitCircleMethod
import LottTheorems.Cubes.MajorArcApprox

namespace LottTheorems.Cubes

/-- Lemma 4.2 at the support in (21), in the normalization used in §5. -/
theorem majorEstimate_proved : MajorEstimate := by
  let C := 126+108*Real.pi
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro X hX R θ r
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  have h := majorArcApproximation (retainedDivisors R)
    (fun _ hd ↦ retainedDivisors_ne_zero R hd) hX θ (q := r.den) r.num
  change |(weightedCubicSum X R θ).re -
      majorArcKernel ((θ-(r.num:ℝ)/r.den)*X^3) * rationalFactorAt R r| ≤
    (C*((r.den:ℝ)/X)) * (1+|θ-(r.num:ℝ)/r.den| *X^3) * arithmeticMass R at h
  rw [← Rat.cast_def] at h
  calc
    _ = |(weightedCubicSum X R θ).re -
        majorArcKernel ((θ-r)*X^3) * rationalFactorAt R r| := by rw [mul_comm (rationalFactorAt R r)]
    _ ≤ _ := h
    _ = _ := by ring

end LottTheorems.Cubes
