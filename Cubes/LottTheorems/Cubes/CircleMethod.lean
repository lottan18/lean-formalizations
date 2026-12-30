import LottTheorems.Cubes.Assembly

namespace LottTheorems.Cubes

/-- The inputs to §5 after setting R = X^(1/20) and Q = X^(4/5).
A bounds the arithmetic weight. The last three clauses express the rational
lower bound and the major- and minor-arc estimates. The bound at zero follows
in the paper from the major-arc approximation at 0/1. -/
def CircleMethodEstimates : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K X₀ : ℝ, 1 ≤ K ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    let R := X ^ (1 / 20 : ℝ)
    let Q := X ^ (4 / 5 : ℝ)
    ∃ (b : ℕ → ℝ) (S : ℚ → ℝ) (A : ℝ),
      let T := cubePolynomial ⌊X⌋₊ 0 b
      0 ≤ A ∧ A ≤ K * R^3 * X^δ ∧ 1 / 2 ≤ T 0 ∧
      (∀ r : ℚ, (r.den : ℝ) ≤ Q → -(K * R⁻¹ * (r.den : ℝ)^δ) ≤ S r) ∧
      (∀ (θ : ℝ) (r : ℚ), (r.den : ℝ) ≤ Q →
        |T θ - S r * majorArcKernel ((θ-r) * X^3)| ≤
          (K*A/X) * ((r.den : ℝ) * (1 + |θ-(r : ℝ)| * X^3))) ∧
      (∀ (θ : ℝ) (r : ℚ), Q < (r.den : ℝ) → (r.den : ℝ) ≤ X^3/Q →
        |θ-(r : ℝ)| ≤ 1/(r.den : ℝ)^2 → |T θ| ≤ K*A*X^δ*Q^(-1/4 : ℝ))

theorem witnessEstimate_of_circleMethodEstimates (h : CircleMethodEstimates) :
    WitnessEstimate := by
  apply witnessEstimate_of_largeScaleInput
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, X₀, hK, hX₀, hh⟩ := h δ hδ
  have hKpos : 0 < K := by linarith
  refine ⟨K + 3*K^2, X₀, by positivity, hX₀, ?_⟩
  intro X hlarge
  have hX1 := hX₀.trans hlarge
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  let R := X ^ (1/20 : ℝ)
  let Q := X ^ (4/5 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hX _
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX1 (by norm_num)
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hQX : Q ≤ X := by
    calc Q ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
         _ = X := Real.rpow_one _
  obtain ⟨b, S, A, hA, hsize, hz, har, hmaj, hmin⟩ := hh X hlarge
  refine ⟨b, ?_, hz⟩
  intro θ
  let u := X^δ
  let v := X^(-1/20 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hX1 hδ.le
  have hu0 : 0 ≤ u := by linarith
  have hv : 0 < v := Real.rpow_pos_of_pos hX _
  have hu2 : u*u = X^ε := by
    dsimp [u]
    rw [← Real.rpow_add hX]
    congr 1
    dsimp [δ]
    ring
  have hvu : v*(u*u) = X^(-(1/20 : ℝ)+ε) := by
    rw [hu2, ← Real.rpow_add hX]
    congr 1
    ring
  obtain ⟨hbal₁, hbal₂, hbal₃⟩ := balanced_arc_errors hX
  change R⁻¹ = v at hbal₁
  change R^3*Q/X = v at hbal₂
  change R^3*Q^(-1/4 : ℝ) = v at hbal₃
  have hs (r : ℚ) (hq : (r.den : ℝ) ≤ Q) : -(K * R⁻¹ * u) ≤ S r := by
    apply le_trans _ (har r hq)
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (by positivity) (hq.trans hQX) hδ.le
  have ht := lower_bound_from_arcs (cubePolynomial ⌊X⌋₊ 0 b) S hQ1 hQX
    (by positivity : 0 ≤ K*R⁻¹*u) (by positivity : 0 ≤ K*A/X)
    (by positivity : 0 ≤ K*A*X^δ*Q^(-1/4 : ℝ)) hs hmaj hmin θ
  apply le_trans _ ht
  apply neg_le_neg
  change K*R⁻¹*u + 2*(K*A/X)*Q + K*A*u*Q^(-1/4 : ℝ) ≤ _
  have hu_le : u ≤ u*u := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu)]
  change A ≤ K*R^3*u at hsize
  calc
    _ ≤ K*R⁻¹*(u*u) + 2*(K*(K*R^3*u)/X)*Q + K*(K*R^3*u)*u*Q^(-1/4 : ℝ) := by gcongr
    _ = K*v*(u*u) + 2*K^2*(R^3*Q/X)*u + K^2*(R^3*Q^(-1/4 : ℝ))*(u*u) := by rw [hbal₁]; ring
    _ ≤ K*v*(u*u) + 2*K^2*v*(u*u) + K^2*v*(u*u) := by rw [hbal₂, hbal₃]; gcongr
    _ = (K + 3*K^2) * (v*(u*u)) := by ring
    _ = _ := by rw [hvu]

end LottTheorems.Cubes
