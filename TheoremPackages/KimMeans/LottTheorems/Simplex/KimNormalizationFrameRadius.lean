import LottTheorems.Simplex.KimNormalizationFrame

/-! # The radius for counting quotient lattices

If β is the height of the normalized rank-k quotient, the upper
height is α · α^(−k/s) · β. Thus the cutoff H for the upper member
of the flag becomes (H/α) α^(k/s) on the unimodular quotient.
Its s-th power supplies the factor α^k in the radial integral. -/

noncomputable section
open Matrix Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
namespace LottTheorems.Simplex.Kim
variable {r s k : ℕ}

def quotientRadius (k s : ℕ) (H α : ℝ) := H / α * α ^ ((k:ℝ)/s)

theorem measurable_quotientRadius (k s : ℕ) (H : ℝ) :
    Measurable (quotientRadius k s H) :=
  (measurable_const.div measurable_id).mul (measurable_id.pow_const _)

theorem quotientRadius_nonneg {H α : ℝ} (hH : 0 ≤ H) (hα : 0 ≤ α) (k s : ℕ) :
    0 ≤ quotientRadius k s H α := by
  unfold quotientRadius
  positivity

theorem quotientRadius_pos {H α : ℝ} (hH : 0 < H) (hα : 0 < α) (k s : ℕ) :
    0 < quotientRadius k s H α := by
  unfold quotientRadius
  positivity

theorem quotientRadius_pow (k : ℕ) (hs : 0 < s) (H : ℝ) {α : ℝ} (hα : 0 < α) :
    (quotientRadius k s H α)^s = α^k * (H/α)^s := by
  rw [quotientRadius,mul_pow,← Real.rpow_mul_natCast hα.le,
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast,mul_comm]

theorem scaled_quotient_le_iff (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false)
    (B : Submodule ℤ (Fin s → ℤ)) (hB : finrank ℤ B = k) (H : ℝ) :
    |(tl p⁻¹).det| * transportedDet (matrixOperator s (br p⁻¹)) B ≤ H ↔
      kimHeight B (radialFrames hr hs p).2.2 ≤ quotientRadius k s H (|(tl p).det|⁻¹) := by
  have hα := radial_positive p
  have hq := Real.rpow_pos_of_pos hα ((k:ℝ)/s)
  rw [abs_tl_inverse,quotient_height_rpow hr hs p hp B,hB,neg_div,Real.rpow_neg hα.le,
    quotientRadius,← le_div_iff₀' hα,inv_mul_eq_div,div_le_iff₀ hq]

theorem scaled_quotient_on_section (hr : 0 < r) (hs : 0 < s) {p : P r s}
    {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}
    (hp : p ∈ sectionOf hr hs (diagonalDomain D₁ D₂))
    (B : Submodule ℤ (Fin s → ℤ)) (hB : finrank ℤ B = k) (H : ℝ) :
    |(tl p⁻¹).det| * transportedDet (matrixOperator s (br p⁻¹)) B ≤ H ↔
      kimHeight B (radialFrames hr hs p).2.2 ≤ quotientRadius k s H (|(tl p).det|⁻¹) :=
  scaled_quotient_le_iff hr hs p hp.1.1 B hB H

end LottTheorems.Simplex.Kim
