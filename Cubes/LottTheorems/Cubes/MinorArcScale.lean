import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The uniform cutoff estimate in Lemma 4.3
On the minor arcs the right hand side of (32) admits a single bound at
every length Y ≤ X. Raising the length-dependent part to its fourth power
gives the increasing polynomial Y⁴/q + Y³ + qY.
-/
namespace LottTheorems.Cubes

private lemma fourth_root_weyl (Y q : ℝ) (hY : 0 < Y) (hq : 0 < q) :
    Y * (q⁻¹ + Y⁻¹ + q/Y^3)^(1/4 : ℝ) =
      (Y^4/q + Y^3 + q*Y)^(1/4 : ℝ) := by
  have h : (Y^4 : ℝ)^(1/4 : ℝ) = Y := by
    rw [← Real.rpow_natCast_mul hY.le]
    norm_num
  calc
    _ = (Y^4 : ℝ)^(1/4 : ℝ) * (q⁻¹ + Y⁻¹ + q/Y^3)^(1/4 : ℝ) := by rw [h]
    _ = (Y^4 * (q⁻¹ + Y⁻¹ + q/Y^3))^(1/4 : ℝ) :=
      (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = _ := by
      congr 1
      rw [div_eq_mul_inv]
      field_simp

/-- Uniformity in the length of the Weyl partial sums used for summation by parts. -/
theorem weyl_rhs_minor_arc {ε X Y Q q : ℝ}
    (hε : 0 ≤ ε) (hY : 0 < Y) (hYX : Y ≤ X) (hQ : 0 < Q)
    (hQX : Q ≤ X) (hQq : Q ≤ q) (hq : q ≤ X^3/Q) :
    Y^(1+ε) * (q⁻¹ + Y⁻¹ + q/Y^3)^(1/4 : ℝ) ≤
      3^(1/4 : ℝ) * X^(1+ε) * Q^(-(1/4 : ℝ)) := by
  have hX := hY.trans_le hYX
  have hqpos := hQ.trans_le hQq
  have hmono : Y^4/q + Y^3 + q*Y ≤ X^4/q + X^3 + q*X := by gcongr
  have hsum : q⁻¹ + X⁻¹ + q/X^3 ≤ 3 * Q⁻¹ := by
    have h1 := inv_anti₀ hQ hQq
    have h2 := inv_anti₀ hQ hQX
    have h3 : q/X^3 ≤ Q⁻¹ := by
      rw [div_le_iff₀ (pow_pos hX _)]
      simpa [div_eq_mul_inv, mul_comm] using hq
    linarith
  have E (t : ℝ) (ht : 0 < t) :
      t^(1+ε) * (q⁻¹ + t⁻¹ + q/t^3)^(1/4 : ℝ) =
      t^ε * (t^4/q + t^3 + q*t)^(1/4 : ℝ) := by
    rw [Real.rpow_add ht, Real.rpow_one, ← fourth_root_weyl t q ht hqpos]
    ring
  calc
    _ = _ := E Y hY
    _ ≤ X^ε * (X^4/q + X^3 + q*X)^(1/4 : ℝ) := by
      exact mul_le_mul (Real.rpow_le_rpow hY.le hYX hε)
        (Real.rpow_le_rpow (by positivity) hmono (by norm_num)) (by positivity) (by positivity)
    _ = _ := (E X hX).symm
    _ ≤ X^(1+ε) * (3 * Q⁻¹)^(1/4 : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum (by norm_num))
        (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hQ.le,
        Real.rpow_neg hQ.le]
      ring

end LottTheorems.Cubes
