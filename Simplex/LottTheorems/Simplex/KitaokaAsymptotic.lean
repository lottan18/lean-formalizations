import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The analytic implication of Kitaoka's Theorems B and C used in §5.
For a fixed Gram shape, the determinant term gives the power a. The error,
relative to that power, has exponent (k+1-d/2)/2. -/
namespace LottTheorems.Simplex
open Filter Topology

theorem eventually_representation_lower {k d : ℕ} (hd : 2*k+3 ≤ d)
    (r : ℕ → ℕ) (main : ℕ → ℝ) (a b E : ℝ) (hb : 0 < b)
    (hlower : ∀ᶠ n : ℕ in atTop, b*(n:ℝ)^a ≤ main n)
    (herror : ∀ᶠ n : ℕ in atTop, |(r n:ℝ)-main n| ≤
      E * (n:ℝ)^(((k:ℝ)+1-(d:ℝ)/2)/2) * (n:ℝ)^a) :
    ∀ᶠ n : ℕ in atTop, (b/2)*(n:ℝ)^a ≤ (r n:ℝ) := by
  let δ := ((d:ℝ)/2-(k:ℝ)-1)/2
  have hδ : 0 < δ := by
    dsimp [δ]
    have hh : (2:ℝ)*k+3 ≤ d := by exact_mod_cast hd
    linarith
  have hdecay : Tendsto (fun n : ℕ => E*(n:ℝ)^(-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := E)).mul
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop)
  have hsmall := hdecay.eventually_lt_const (show 0 < b/2 by linarith)
  filter_upwards [hlower,herror,hsmall] with n hn he hs
  have heq : ((k:ℝ)+1-(d:ℝ)/2)/2 = -δ := by dsimp [δ]; ring
  rw [heq] at he
  have hbound : E*(n:ℝ)^(-δ)*(n:ℝ)^a ≤ (b/2)*(n:ℝ)^a :=
    mul_le_mul_of_nonneg_right hs.le (Real.rpow_nonneg (by positivity) _)
  linarith [(abs_le.mp (he.trans hbound)).1]

end LottTheorems.Simplex
