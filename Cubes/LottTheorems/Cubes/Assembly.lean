import LottTheorems.Cubes.Arcs
import LottTheorems.Cubes.Kernel
import LottTheorems.Cubes.Witness

namespace LottTheorems.Cubes

/-- The major/minor arc split in §5, with separate error bounds B, E, M. -/
theorem lower_bound_from_arcs (T : ℝ → ℝ) (S : ℚ → ℝ) {X Q B E M : ℝ}
    (hQ : 1 ≤ Q) (hQX : Q ≤ X) (hB : 0 ≤ B) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (harith : ∀ r : ℚ, (r.den : ℝ) ≤ Q → -B ≤ S r)
    (hmajor : ∀ (θ : ℝ) (r : ℚ), (r.den : ℝ) ≤ Q →
      |T θ - S r * majorArcKernel ((θ - r) * X^3)| ≤ E *
        ((r.den : ℝ) * (1 + |θ - (r : ℝ)| * X^3)))
    (hminor : ∀ (θ : ℝ) (r : ℚ), Q < (r.den : ℝ) → (r.den : ℝ) ≤ X^3/Q →
      |θ - (r : ℝ)| ≤ 1 / (r.den : ℝ)^2 → |T θ| ≤ M) (θ : ℝ) :
    -(B + 2 * E * Q + M) ≤ T θ := by
  obtain ⟨r, _, hden, hnear, hprec⟩ := exists_arc_approximation θ hQ hQX
  have hX : 0 < X := by linarith
  by_cases hsmall : (r.den : ℝ) ≤ Q
  · let J := majorArcKernel ((θ - (r : ℝ)) * X^3)
    obtain ⟨hj0, hj1⟩ := majorArcKernel_bounds ((θ - (r : ℝ)) * X^3)
    have hmain : -B ≤ S r * J := calc
      -B ≤ -B * J := by nlinarith [mul_nonneg hB (sub_nonneg.mpr hj1)]
      _ ≤ S r * J := mul_le_mul_of_nonneg_right (harith r hsmall) hj0
    have herr := (hmajor θ r hsmall).trans (mul_le_mul_of_nonneg_left
      (major_arc_error_factor (Nat.cast_pos.mpr r.pos) hX hsmall hprec) hE)
    have hlow := (abs_le.mp herr).1
    change -(E * (2 * Q)) ≤ T θ - S r * J at hlow
    linarith
  · have h := (abs_le.mp (hminor θ r (lt_of_not_ge hsmall) hden hnear)).1
    have hQ0 : 0 ≤ Q := by linarith
    nlinarith [mul_nonneg hE hQ0]

end LottTheorems.Cubes
