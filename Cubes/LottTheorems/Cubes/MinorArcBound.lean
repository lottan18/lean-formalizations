import LottTheorems.Cubes.MinorWeights
import LottTheorems.Cubes.MinorRamanujan
import LottTheorems.Cubes.Construction
import CubicWeyl

/-! # Lemma 4.3 for the constructed cubic polynomial
The uniform cubic Weyl estimate (32), Abel summation and finite Fourier
orthogonality give the minor-arc inequality with the exact mass (30).
-/
open Finset
namespace LottTheorems.Cubes
noncomputable section

private theorem twisted_range_eq (X θ ξ : ℝ) :
    (∑ n ∈ range ⌊X⌋₊, oscillatingWeight X θ (n+1) * linearPhase ξ (n+1)) =
      ∑ n ∈ Icc 1 ⌊X⌋₊, (smoothCubicWeight X n : ℂ) *
        CircleMethod.stdExp (θ * (n : ℝ)^3 + ξ * n) := by
  apply sum_bij (fun (n : ℕ) _ => n+1)
  · intro n hn
    exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hn; omega⟩
  · intro i _ j _ h
    omega
  · intro b hb
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨b-1, mem_range.mpr (by omega), by omega⟩
  · intro n _
    rw [← Nat.cast_succ, oscillatingWeight_mul_linearPhase, CircleMethod.stdExp_def]
    apply congrArg ((smoothCubicWeight X (n+1 : ℕ) : ℂ) * ·)
    apply congrArg Complex.exp
    push_cast
    ring

/-- Lemma 4.3 bounds the actual weighted complex sum for every reduced
rational in the minor-arc denominator range. -/
theorem minorArc_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ (X Q R θ : ℝ) (r : ℚ),
      0 < Q → Q ≤ X → Q ≤ (r.den : ℝ) → (r.den : ℝ) ≤ X^3/Q →
      |θ-(r : ℝ)| ≤ 1/(r.den : ℝ)^2 →
      ‖weightedCubicSum X R θ‖ ≤ K * arithmeticMass R * X^δ * Q^(-(1/4 : ℝ)) := by
  obtain ⟨C,hC,H⟩ := CircleMethod.cubicWeyl_with_linear_twist hδ
  let K := 42 * C * 3^(1/4 : ℝ)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro X Q R θ r hQ hQX hQq hq hθ
  have hfrac : |θ - (r.num : ℝ)/(r.den : ℝ)| ≤ 1/(r.den : ℝ)^2 := by
    simpa only [Rat.cast_def] using hθ
  have hcop : IsCoprime r.num (r.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast r.den ▸ r.reduced)
  have htwist (ξ : ℝ) : ‖∑ n ∈ range ⌊X⌋₊,
      oscillatingWeight X θ (n+1) * linearPhase ξ (n+1)‖ ≤ K * X^δ * Q^(-(1/4 : ℝ)) := by
    rw [twisted_range_eq]
    exact weighted_sum_of_weyl hδ.le hC.le hQ hQX hQq hq
      (fun n : ℕ => CircleMethod.stdExp (θ * (n : ℝ)^3 + ξ * n))
      (fun M hM _ => H M r.den r.num θ ξ hM r.pos hcop hfrac)
  calc
    ‖weightedCubicSum X R θ‖ ≤ (K * X^δ * Q^(-(1/4 : ℝ))) * arithmeticMass R :=
      norm_minor_ramanujan_sum_le X θ R htwist
    _ = _ := by ring

/-- The real trigonometric formulation of Lemma 4.3 used in Section 5. -/
theorem minorArc_polynomial_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ (X Q R θ : ℝ) (r : ℚ),
      0 < Q → Q ≤ X → Q ≤ (r.den : ℝ) → (r.den : ℝ) ≤ X^3/Q →
      |θ-(r : ℝ)| ≤ 1/(r.den : ℝ)^2 →
      |cubePolynomial ⌊X⌋₊ 0 (polynomialCoefficient X R) θ| ≤
        K * arithmeticMass R * X^δ * Q^(-(1/4 : ℝ)) := by
  obtain ⟨K,hK,H⟩ := minorArc_bound hδ
  refine ⟨K,hK,?_⟩
  intro X Q R θ r hQ hQX hQq hq hθ
  rw [← weightedCubicSum_re]
  exact (Complex.abs_re_le_norm _).trans (H X Q R θ r hQ hQX hQq hq hθ)

end
end LottTheorems.Cubes
