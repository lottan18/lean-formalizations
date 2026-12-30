import LottTheorems.Simplex.KimNormalizationFrameCount
import LottTheorems.Simplex.KimLiftHeight
import LottTheorems.Simplex.KimRefold

/-! # Height comparisons on the section

The first lattice is the coordinate lattice, and the upper one is
the inverse image of a primitive quotient lattice. In particular
the resulting count depends only on α and the second frame. -/

noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s k : ℕ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}

theorem slab_iff_quotient (hr : 0 < r) (hs : 0 < s) {p : P r s}
    (hp : p ∈ sectionOf hr hs (diagonalDomain D₁ D₂))
    (B : QuotientLattices s k) (H₁ H₂ : ℝ) :
    p ∈ slab (fibreEquiv r s k B) H₁ H₂ ↔ |(tl p).det|⁻¹ ≤ H₁ ∧
      kimHeight B.val (radialFrames hr hs p).2.2 ≤ quotientRadius k s H₂ (|(tl p).det|⁻¹) := by
  change kimHeight (baseLattice r s) p.val ≤ H₁ ∧
    kimHeight (liftLattice r B.val) p.val ≤ H₂ ↔ _
  rw [base_height,abs_tl_inverse,lift_height,scaled_quotient_on_section hr hs hp B.val B.property.2]

theorem fibre_sum_on_section (hr : 0 < r) (hs : 0 < s) {p : P r s}
    (hp : p ∈ sectionOf hr hs (diagonalDomain D₁ D₂))
    (k : ℕ) (H₁ H₂ : ℝ) :
    (∑' G : Fibre r s (r+k), (slab G H₁ H₂).indicator (fun _ => (1:ℝ≥0∞)) p) =
      if |(tl p).det|⁻¹ ≤ H₁ then
        quotientCount k (quotientRadius k s H₂ (|(tl p).det|⁻¹)) (radialFrames hr hs p).2.2
      else 0 := by
  classical
  rw [← (fibreEquiv r s k).tsum_eq]
  by_cases h : |(tl p).det|⁻¹ ≤ H₁
  · rw [if_pos h,quotientCount]
    apply tsum_congr
    intro B
    simp only [Set.indicator,slab_iff_quotient hr hs hp,h,true_and]
  · rw [if_neg h]
    simp [Set.indicator,slab_iff_quotient hr hs hp,h]

end LottTheorems.Simplex.Kim
