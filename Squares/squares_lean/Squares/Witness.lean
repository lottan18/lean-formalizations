import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Square-frequency witnesses and normalization

This module proves the last algebraic step of the upper construction. It does
not prove the uniform estimate for the manuscript's Gaussian sum. That estimate
is an explicit hypothesis of `normalize_witness`.
-/

noncomputable section
open scoped BigOperators

namespace Squares

/-- A real cosine polynomial with positive square frequencies at most `X²`. -/
def squarePolynomial (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ n ∈ Finset.Icc 1 X, a n * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)

/-- The exact positivity and normalization conditions in the manuscript. -/
def IsSquareWitness (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ θ : ℝ, 0 ≤ squarePolynomial X a₀ a θ) ∧
  squarePolynomial X a₀ a 0 = 1

@[simp] theorem squarePolynomial_zero (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    squarePolynomial X a₀ a 0 = a₀ + ∑ n ∈ Finset.Icc 1 X, a n := by
  simp [squarePolynomial]

theorem squarePolynomial_normalize (X : ℕ) (w : ℕ → ℝ) (ε d θ : ℝ) :
    squarePolynomial X (ε / d) (fun n => w n / d) θ =
      (ε + squarePolynomial X 0 w θ) / d := by
  simp only [squarePolynomial, zero_add]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← add_div]

/-- Adding the uniform error and dividing by the value at zero produces an
actual square-frequency witness; signed coefficients are permitted. -/
theorem normalize_witness (X : ℕ) (w : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hzero : 0 < squarePolynomial X 0 w 0)
    (hlower : ∀ θ : ℝ, -ε ≤ squarePolynomial X 0 w θ) :
    IsSquareWitness X
      (ε / (ε + squarePolynomial X 0 w 0))
      (fun n => w n / (ε + squarePolynomial X 0 w 0)) := by
  have hd : 0 < ε + squarePolynomial X 0 w 0 := add_pos_of_nonneg_of_pos hε hzero
  constructor
  · intro θ
    rw [squarePolynomial_normalize]
    exact div_nonneg (by linarith [hlower θ]) hd.le
  · rw [squarePolynomial_normalize]
    exact div_self hd.ne'

/-- Explicit constant-coefficient estimate before any asymptotic substitution. -/
theorem normalized_constant_bound (ε B m : ℝ)
    (hε : 0 ≤ ε) (hm : 0 < m) (hB : m ≤ B) :
    0 ≤ ε / (ε + B) ∧ ε / (ε + B) ≤ ε / m := by
  have hd : 0 < ε + B := by linarith
  constructor
  · exact div_nonneg hε hd.le
  · apply (div_le_div_iff₀ hd hm).2
    nlinarith

/-- The closed sector with angle at most π/4, expressed without branch choices. -/
def InQuarterSector (z : ℂ) : Prop := |z.im| ≤ z.re

theorem quarterSector_re_nonneg {z : ℂ} (hz : InQuarterSector z) : 0 ≤ z.re :=
  (abs_nonneg _).trans hz

/-- The geometric observation used in Section 8, including boundary points. -/
theorem quarterSector_mul_re_nonneg {z w : ℂ}
    (hz : InQuarterSector z) (hw : InQuarterSector w) : 0 ≤ (z * w).re := by
  have hmul : |z.im| * |w.im| ≤ z.re * w.re :=
    mul_le_mul hz hw (abs_nonneg _) (quarterSector_re_nonneg hz)
  have him : z.im * w.im ≤ |z.im| * |w.im| := by
    rw [← abs_mul]
    exact le_abs_self _
  simp only [Complex.mul_re]
  linarith

/-- A quantitative substitute for `arg(b(1+O(c₀))) ∈ (-π/4,π/4)`. -/
theorem quarterSector_of_close {z : ℂ} {b : ℝ}
    (hclose : ‖z - (b : ℂ)‖ ≤ b / 2) : InQuarterSector z := by
  have hre : |z.re - b| ≤ b / 2 := by
    calc
      |z.re - b| = |(z - (b : ℂ)).re| := by simp
      _ ≤ ‖z - (b : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ b / 2 := hclose
  have him : |z.im| ≤ b / 2 := by
    calc
      |z.im| = |(z - (b : ℂ)).im| := by simp
      _ ≤ ‖z - (b : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ b / 2 := hclose
  have := (abs_le.mp hre).1
  dsimp [InQuarterSector]
  linarith

/-- Propagates an absolute approximation error after sector positivity. -/
theorem real_lower_bound_of_approx {B z w : ℂ} {E : ℝ}
    (hz : InQuarterSector z) (hw : InQuarterSector w)
    (herr : ‖B - z * w‖ ≤ E) : -E ≤ B.re := by
  have hmain := quarterSector_mul_re_nonneg hz hw
  have hreal : |B.re - (z * w).re| ≤ E := by
    calc
      |B.re - (z * w).re| = |(B - z * w).re| := by simp
      _ ≤ ‖B - z * w‖ := Complex.abs_re_le_norm _
      _ ≤ E := herr
  have := (abs_le.mp hreal).1
  linarith

end Squares
