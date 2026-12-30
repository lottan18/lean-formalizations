import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative choice of grid size from Appendix A. -/
namespace LottTheorems.Simplex

theorem exists_gridScale (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ N : ℕ, 0 < N ∧
      C / (N:ℝ)^c < α ∧ b * α^(c⁻¹) ≤ 1 / (N:ℝ) := by
  let D := (C+1)^(c⁻¹)
  have hD : 1 ≤ D := Real.one_le_rpow (by linarith) (inv_nonneg.mpr hc.le)
  refine ⟨(2*D)⁻¹, by positivity, ?_⟩
  intro α hα hα1
  let X := ((C+1)/α)^(c⁻¹)
  have hX : 1 ≤ X := Real.one_le_rpow ((le_div_iff₀ hα).mpr (by linarith))
    (inv_nonneg.mpr hc.le)
  let N := ⌈X⌉₊
  have hceil : X ≤ (N:ℝ) := Nat.le_ceil _
  have hN' : 0 < (N:ℝ) := lt_of_lt_of_le zero_lt_one (hX.trans hceil)
  have hupper : (N:ℝ) ≤ 2*X := by
    have ht := Nat.ceil_lt_add_one (zero_le_one.trans hX)
    change (⌈X⌉₊:ℝ) ≤ 2*X
    linarith
  refine ⟨N, by exact_mod_cast hN', ?_, ?_⟩
  · have hpow := Real.rpow_le_rpow (zero_le_one.trans hX) hceil hc.le
    have hxpow : X^c = (C+1)/α := Real.rpow_inv_rpow (by positivity) hc.ne'
    rw [hxpow] at hpow
    apply (div_lt_iff₀ (Real.rpow_pos_of_pos hN' _)).mpr
    have hh := (div_le_iff₀ hα).mp hpow
    linarith
  · have hrewrite : X = D/α^(c⁻¹) :=
      Real.div_rpow (by linarith) hα.le _
    have ha' := Real.rpow_pos_of_pos hα c⁻¹
    rw [hrewrite] at hupper
    have hupper' : (N:ℝ) * α^(c⁻¹) ≤ 2*D := by
      rw [← mul_div_assoc] at hupper
      exact (le_div_iff₀ ha').mp hupper
    have h2D : 0 < 2*D := by linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hN', div_mul_eq_mul_div, div_le_iff₀ h2D]
    linarith

end LottTheorems.Simplex
