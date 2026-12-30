import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Cubic van der Corput witnesses
Fan, Lott, Magyar, Matolcsi and Ruzsa, arXiv:2611.05267v2, §§1 and 5.
The two main statements are propositions. -/

namespace LottTheorems.Cubes

noncomputable section

/-- The real cosine polynomial in (4), with constant term written separately. -/
def cubePolynomial (M : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ n ∈ Finset.Icc 1 M, a n * Real.cos (2 * Real.pi * (n : ℝ) ^ 3 * θ)

/-- Theorem 1.1, uniformly in real X ≥ 1. -/
def WitnessEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    ∃ (a₀ : ℝ) (a : ℕ → ℝ), 0 ≤ a₀ ∧ a₀ ≤ C * X ^ (-(1 / 20 : ℝ) + ε) ∧
      (∀ θ : ℝ, 0 ≤ cubePolynomial ⌊X⌋₊ a₀ a θ) ∧ cubePolynomial ⌊X⌋₊ a₀ a 0 = 1

/-- Ordered pairs account for both signs of the cube difference. -/
def CubeDifferenceFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ n : ℕ, 0 < n → x ≠ y + n ^ 3

/-- Corollary 1.2 for the interval {1,…,N}. -/
def DifferenceEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → CubeDifferenceFree A →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ ((59 / 60 : ℝ) + ε)

/-- The normalization at the end of §5. -/
theorem normalize_lower_bound {M : ℕ} (b : ℕ → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hlower : ∀ θ, -η ≤ cubePolynomial M 0 b θ)
    (hzero : 1 / 2 ≤ cubePolynomial M 0 b 0) :
    ∃ (a₀ : ℝ) (a : ℕ → ℝ), 0 ≤ a₀ ∧ a₀ ≤ 2 * η ∧
      (∀ θ, 0 ≤ cubePolynomial M a₀ a θ) ∧ cubePolynomial M a₀ a 0 = 1 := by
  let D := cubePolynomial M 0 b 0 + η
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨η / D, fun n => b n / D, div_nonneg hη hD.le, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hD).2
    have h : 1 ≤ 2 * D := by dsimp [D]; linarith
    nlinarith [mul_nonneg hη (sub_nonneg.mpr h)]
  all_goals
    have heq (θ : ℝ) : cubePolynomial M (η / D) (fun n => b n / D) θ =
        (cubePolynomial M 0 b θ + η) / D := by
      unfold cubePolynomial
      simp only [zero_add, add_div, Finset.sum_div]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      ring
  · intro θ
    rw [heq]
    exact div_nonneg (by linarith [hlower θ]) hD.le
  · rw [heq]
    exact div_self hD.ne'

/-- The two analytic conclusions needed before the normalization in §5. -/
def LargeScaleInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ b : ℕ → ℝ, (∀ θ, -(K * X ^ (-(1 / 20 : ℝ) + ε)) ≤
      cubePolynomial ⌊X⌋₊ 0 b θ) ∧ 1 / 2 ≤ cubePolynomial ⌊X⌋₊ 0 b 0

theorem witnessEstimate_of_largeScaleInput (h : LargeScaleInput) : WitnessEstimate := by
  intro ε hε
  obtain ⟨K, X₀, hK, hX₀, hb⟩ := h ε hε
  let e := -(1 / 20 : ℝ) + ε
  let C := max (2 * K) (X₀ ^ |e|)
  have hK' : 2 * K ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < 2 * K) hK', ?_⟩
  intro X hX
  have hXpos : 0 < X := by linarith
  have hXe : 0 < X ^ e := Real.rpow_pos_of_pos hXpos _
  by_cases hlarge : X₀ ≤ X
  · obtain ⟨b, hlo, hz⟩ := hb X hlarge
    obtain ⟨a₀, a, h₀, ha, hp, hn⟩ := normalize_lower_bound b (mul_nonneg hK.le hXe.le) hlo hz
    refine ⟨a₀, a, h₀, ha.trans ?_, hp, hn⟩
    calc 2 * (K * X ^ e) = (2 * K) * X ^ e := by ring
         _ ≤ C * X ^ e := mul_le_mul_of_nonneg_right hK' hXe.le
  · have hpow : X ^ (-e) ≤ C := calc
          X ^ (-e) ≤ X ^ |e| := Real.rpow_le_rpow_of_exponent_le hX (neg_le_abs e)
          _ ≤ X₀ ^ |e| := Real.rpow_le_rpow hXpos.le (le_of_not_ge hlarge) (abs_nonneg e)
          _ ≤ C := le_max_right _ _
    rw [Real.rpow_neg hXpos.le] at hpow
    have hone : 1 ≤ C * X ^ e := (div_le_iff₀ hXe).1 (by simpa [one_div] using hpow)
    exact ⟨1, fun _ => 0, zero_le_one, hone, by simp [cubePolynomial], by simp [cubePolynomial]⟩

end
end LottTheorems.Cubes
