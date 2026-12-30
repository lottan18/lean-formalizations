import LottTheorems.Simplex.KimNormalization

/-! # Comparing the constants in the two orders

The comparison uses the flag of ranks 1 and b. With the product
formula for a(n,b), cancellation gives the same density whether
we fix the line or the rank-b member first. -/

noncomputable section
open SimplexDensity.LatticeCount
namespace LottTheorems.Simplex.Kim
variable {n b : ℕ}

theorem rank_coefficient_product {r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    kimLatticeCoefficient n r = kimProduct n /
      ((n:ℝ) * kimProduct r * kimProduct (n-r)) := by
  have h := kimRankRatio_eq hn hr
  have he := kimProduct_pos r
  have hf := kimProduct_pos (n-r)
  field_simp at h ⊢
  nlinarith

theorem line_recurrence (hb : 1 < b) (hn : b < n) :
    ((n-1:ℕ):ℝ) * kimLatticeCoefficient n 1 * kimLatticeCoefficient (n-1) (b-1) =
      (b:ℝ) * kimLatticeCoefficient n b * kimLatticeCoefficient b 1 := by
  rw [rank_coefficient_product (by omega : 0 < n) (by omega : 1 ≤ n),
    rank_coefficient_product (by omega : 0 < n-1) (by omega : b-1 ≤ n-1),
    rank_coefficient_product (by omega : 0 < n) hn.le,
    rank_coefficient_product (by omega : 0 < b) hb.le,
    show n-1-(b-1) = n-b by omega]
  have h₁ : 0 < n-1 := by omega
  have h₂ : 0 < b := by omega
  have h₃ := kimProduct_pos b
  have h₄ := kimProduct_pos (n-1)
  field_simp

theorem line_flag_coefficient (hb : 1 < b) (hn : b < n) :
    kimTwoFlagCoefficient n 1 b =
      kimLatticeCoefficient n b * ((n:ℝ) / ((n-1:ℕ):ℝ)) * kimLatticeCoefficient b 1 := by
  have h₁ : 0 < n-1 := by omega
  have h₂ : 0 < b := by omega
  unfold kimTwoFlagCoefficient
  field_simp
  linear_combination (n:ℝ) * line_recurrence hb hn

end LottTheorems.Simplex.Kim
