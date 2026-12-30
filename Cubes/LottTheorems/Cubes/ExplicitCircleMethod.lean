import LottTheorems.Cubes.CircleMethod
import LottTheorems.Cubes.Construction
import LottTheorems.Cubes.ArithmeticMassScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Section 5 for the actual polynomial
With R=X^(1/20), Lemma 4.1 and the major arc 0/1 give T_X(0) ≥ 1/2
at large X. We then assemble the three estimates for the exact weights.
-/
namespace LottTheorems.Cubes
noncomputable section
open Filter Topology

def rationalFactorAt (R : ℝ) (r : ℚ) : ℝ :=
  @rationalFactor R r.den ⟨r.pos.ne'⟩ (r.num : ZMod r.den)

@[simp] theorem rationalFactorAt_zero {R : ℝ} (hR : 1 ≤ R) : rationalFactorAt R 0 = 1 := by
  change rationalFactor R ((0 : ℤ) : ZMod 1) = 1
  rw [Int.cast_zero]
  exact rationalFactor_zero hR

/-- Equation (23) for the retained coefficients, at reduced fractions. -/
def RationalEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ r : ℚ,
    -(K * R⁻¹ * (r.den : ℝ)^δ) ≤ rationalFactorAt R r

/-- Lemma 4.2 for the polynomial and weight from the paper. -/
def MajorEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 < X → ∀ R θ : ℝ, ∀ r : ℚ,
    |(weightedCubicSum X R θ).re - rationalFactorAt R r * majorArcKernel ((θ-r)*X^3)| ≤
      (K*arithmeticMass R/X) * ((r.den : ℝ)*(1+|θ-(r:ℝ)| * X^3))

/-- Lemma 4.3, uniformly in the choice of cutoff R and reduced fraction. -/
def MinorEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ (X Q R θ : ℝ) (r : ℚ),
    0 < Q → Q ≤ X → Q ≤ (r.den : ℝ) → (r.den : ℝ) ≤ X^3/Q →
    |θ-(r:ℝ)| ≤ 1/(r.den:ℝ)^2 →
    ‖weightedCubicSum X R θ‖ ≤ K * arithmeticMass R * X^δ * Q^(-(1/4:ℝ))

private theorem zero_large_scale (major : MajorEstimate) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      1/2 ≤ (weightedCubicSum X (X^(1/20:ℝ)) 0).re := by
  obtain ⟨C,hC,hm⟩ := major
  obtain ⟨K,hK,hA⟩ := arithmeticMass_section_five (1/20) (by norm_num)
  have hsmall : ∀ᶠ X : ℝ in atTop, C*K*X^(-(4/5:ℝ)) < 1/2 := by
    have ht : Tendsto (fun X : ℝ ↦ C*K*X^(-(4/5:ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4/5)).const_mul (C*K)
    exact (tendsto_order.mp ht).2 _ (by norm_num)
  obtain ⟨X₁,hX₁⟩ := eventually_atTop.1 hsmall
  refine ⟨max 1 X₁,le_max_left _ _,?_⟩
  intro X hX
  have hX1 := (le_max_left 1 X₁).trans hX
  have hXpos : 0 < X := by linarith
  let R := X^(1/20:ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hX1 (by norm_num)
  have he := hm X hXpos R 0 0
  simp [rationalFactorAt_zero hR] at he
  have hmass := (hA X hX1).2
  have hid : C*(K*R^3*X^(1/20:ℝ))/X = C*K*X^(-(4/5:ℝ)) := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast hXpos.le]
    have e : (1/20:ℝ)*3 + 1/20 - 1 = -(4/5) := by norm_num
    rw [← e, Real.rpow_sub hXpos, Real.rpow_one, Real.rpow_add hXpos]
    ring
  have hu : C*arithmeticMass R/X < 1/2 := calc
    _ ≤ C*(K*R^3*X^(1/20:ℝ))/X := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC.le) hXpos.le
    _ = _ := hid
    _ < _ := hX₁ X ((le_max_right _ _).trans hX)
  have hl := (abs_le.mp he).1
  linarith

theorem circleMethodEstimates_of_explicit (har : RationalEstimate) (hma : MajorEstimate)
    (hmi : MinorEstimate) : CircleMethodEstimates := by
  intro δ hδ
  obtain ⟨X₀,hX₀,hz⟩ := zero_large_scale hma
  obtain ⟨C₁,hC₁,h1⟩ := har δ hδ
  obtain ⟨C₂,hC₂,h2⟩ := hma
  obtain ⟨C₃,hC₃,h3⟩ := hmi δ hδ
  obtain ⟨C₄,hC₄,h4⟩ := arithmeticMass_section_five δ hδ
  let K := max (max C₁ C₂) (max C₃ C₄)
  have h₁ : C₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : C₃ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : C₄ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,X₀,hC₄.trans h₄,hX₀,?_⟩
  intro X hlarge
  have hX1 := hX₀.trans hlarge
  have hX : 0 < X := zero_lt_one.trans_le hX1
  let R := X^(1/20:ℝ)
  let Q := X^(4/5:ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hX1 (by norm_num)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hX _
  have hQX : Q ≤ X := (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (4/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
  have Apos := arithmeticMass_nonneg R
  refine ⟨polynomialCoefficient X R,rationalFactorAt R,arithmeticMass R,Apos,
    (h4 X hX1).2.trans ?_,?_,?_,?_,?_⟩
  · gcongr
  · rw [← weightedCubicSum_re]; exact hz X hlarge
  · intro r _
    exact le_trans (by gcongr) (h1 R hR r)
  · intro θ r _
    rw [← weightedCubicSum_re]
    exact (h2 X hX R θ r).trans (by gcongr)
  · intro θ r hq hq' he
    rw [← weightedCubicSum_re]
    have hconst := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ Apos)
        (Real.rpow_nonneg hX.le δ)) (Real.rpow_nonneg hQ.le (-(1/4:ℝ)))
    simpa only [neg_div] using (Complex.abs_re_le_norm _).trans
      ((h3 X Q R θ r hQ hQX hq.le hq' he).trans hconst)

end
end LottTheorems.Cubes
