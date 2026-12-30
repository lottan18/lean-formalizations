import LottTheorems.Cubes.ArithmeticMass

/-! # Lemma 4.1 at the scale of Section 5 -/

namespace LottTheorems.Cubes

/-- Each term in the arithmetic mass (30) is nonnegative. -/
theorem arithmeticMass_nonneg (R : ℝ) : 0 ≤ arithmeticMass R := by
  apply Finset.sum_nonneg
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  exact mul_nonneg (coefficient_bounds hdpos.ne').1.le (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- The first two bounds on A required in Section 5, with its choice R = X^(1/20). -/
theorem arithmeticMass_section_five (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X : ℝ, 1 ≤ X →
      let R := X ^ (1 / 20 : ℝ)
      0 ≤ arithmeticMass R ∧ arithmeticMass R ≤ K * R ^ 3 * X ^ δ := by
  obtain ⟨C, _, h⟩ := arithmeticMass_le (20 * δ) (by positivity)
  refine ⟨max 1 C, le_max_left _ _, fun X hX ↦ ?_⟩
  let R := X ^ (1 / 20 : ℝ)
  have hXpos : 0 < X := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow hX (by norm_num)
  have hRpos : 0 < R := by linarith
  have hscale : R ^ (20 * δ) = X ^ δ := by
    dsimp [R]
    rw [← Real.rpow_mul hXpos.le]
    congr 1
    ring
  refine ⟨arithmeticMass_nonneg _, (h R hR).trans ?_⟩
  rw [Real.rpow_add hRpos (3 : ℝ) (20 * δ), hscale, Real.rpow_ofNat, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXpos.le δ)
  exact mul_le_mul_of_nonneg_right (le_max_right 1 C) (pow_nonneg hRpos.le 3)

end LottTheorems.Cubes
