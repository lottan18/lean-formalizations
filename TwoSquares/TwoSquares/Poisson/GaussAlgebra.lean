/- Ported from the authors’ single-squares archive for Lean 4.33.1. See UPSTREAM.md. -/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

/-!
# Elementary algebra of the actual quadratic Gauss sums

These are finite sums of the standard complex additive character on `ZMod q`.
The elementary bound suffices to justify the exchange of sums.
-/

open scoped BigOperators

namespace TwoSquares.Poisson.GaussAlgebra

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

@[simp] theorem norm_char (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle x)

/-- The elementary absolute bound, before square-root cancellation. -/
theorem quadraticLinearSum_norm_le (a b : ZMod q) :
    ‖quadraticLinearSum a b‖ ≤ (q : ℝ) := by
  unfold quadraticLinearSum
  calc
    ‖∑ x : ZMod q, ZMod.stdAddChar (a * x^2 + b * x)‖ ≤
      ∑ x : ZMod q, ‖ZMod.stdAddChar (a * x^2 + b * x)‖ := norm_sum_le _ _
    _ = (q : ℝ) := by simp [ZMod.card]

theorem quadraticSum_norm_le (a : ZMod q) : ‖quadraticSum a‖ ≤ (q : ℝ) := by
  simpa only [quadraticLinearSum_zero_linear] using quadraticLinearSum_norm_le a 0

end TwoSquares.Poisson.GaussAlgebra
