import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

/-!
# Elementary algebra of the actual quadratic Gauss sums

These are finite sums of the standard complex additive character on `ZMod q`.
The file proves the fully divisible main term and invariance under invertible
square multipliers. It does not claim the square-root cancellation estimate.
-/

open scoped BigOperators

namespace Squares.GaussAlgebra

variable {q : ℕ} [NeZero q]

/-- The quadratic Gauss sum, including a possible linear term. -/
noncomputable def quadraticLinearSum (a b : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (a * x^2 + b * x)

/-- The manuscript's unnormalized sum `G_q(a)`. -/
noncomputable def quadraticSum (a : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (a * x^2)

theorem quadraticLinearSum_zero_linear (a : ZMod q) :
    quadraticLinearSum a 0 = quadraticSum a := by
  simp [quadraticLinearSum, quadraticSum]

theorem quadraticSum_zero : quadraticSum (0 : ZMod q) = (q : ℂ) := by
  simp [quadraticSum, ZMod.card]

/-- Change of variables by multiplication by a unit. -/
theorem quadraticLinearSum_unit (a b : ZMod q) (u : (ZMod q)ˣ) :
    quadraticLinearSum (a * (u : ZMod q)^2) (b * (u : ZMod q)) =
      quadraticLinearSum a b := by
  unfold quadraticLinearSum
  apply Fintype.sum_equiv u.mulLeft
  intro x
  congr 1
  change a * (u : ZMod q)^2 * x^2 + b * (u : ZMod q) * x =
    a * ((u : ZMod q) * x)^2 + b * ((u : ZMod q) * x)
  ring

/-- A unit-square multiplier does not change a quadratic Gauss sum. -/
theorem quadraticSum_unit_square (a : ZMod q) (u : (ZMod q)ˣ) :
    quadraticSum (a * (u : ZMod q)^2) = quadraticSum a := by
  simpa [quadraticLinearSum_zero_linear] using quadraticLinearSum_unit a 0 u

/-- Natural-number version of unit-square invariance. -/
theorem quadraticSum_coprime_square (a : ZMod q) (v : ℕ) (hv : v.Coprime q) :
    quadraticSum (a * (v : ZMod q)^2) = quadraticSum a := by
  simpa using quadraticSum_unit_square a (ZMod.unitOfCoprime v hv)

/-- The distinguished complete-sum term is exactly `q` whenever `q ∣ D²`. -/
theorem quadraticSum_fully_divisible (a : ZMod q) (D : ℕ) (hD : q ∣ D^2) :
    quadraticSum (a * (D : ZMod q)^2) = (q : ℂ) := by
  have hzero : (D : ZMod q)^2 = 0 := by
    have h := (ZMod.natCast_zmod_eq_zero_iff_dvd (D^2) q).mpr hD
    simpa using h
  rw [hzero, mul_zero, quadraticSum_zero]

/-- The normalized distinguished term is exactly one. -/
theorem normalized_fully_divisible (a : ZMod q) (D : ℕ) (hD : q ∣ D^2) :
    quadraticSum (a * (D : ZMod q)^2) / (q : ℂ) = 1 := by
  rw [quadraticSum_fully_divisible a D hD]
  exact div_self (by exact_mod_cast (NeZero.ne q))

/-- The elementary absolute bound, before square-root cancellation. -/
theorem quadraticLinearSum_norm_le (a b : ZMod q) :
    ‖quadraticLinearSum a b‖ ≤ (q : ℝ) := by
  unfold quadraticLinearSum
  calc
    ‖∑ x : ZMod q, ZMod.stdAddChar (a * x^2 + b * x)‖ ≤
      ∑ x : ZMod q, ‖ZMod.stdAddChar (a * x^2 + b * x)‖ := norm_sum_le _ _
    _ = (q : ℝ) := by simp [ZMod.stdAddChar_apply, ZMod.card]

theorem quadraticSum_norm_le (a : ZMod q) : ‖quadraticSum a‖ ≤ (q : ℝ) := by
  simpa only [quadraticLinearSum_zero_linear] using quadraticLinearSum_norm_le a 0

end Squares.GaussAlgebra
