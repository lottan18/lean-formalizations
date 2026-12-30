import LottTheorems.Simplex.KimInsideScaling
import LottTheorems.Simplex.KimNormalizationFrameCount

/-! The second disintegration, with the outer lattice held fixed. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim.Inside
variable {r s k : ℕ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}

def insideRadius (k r : ℕ) (H α : ℝ) := H / Real.exp (Real.log α / r * k)

theorem measurable_radius (k r : ℕ) (H : ℝ) : Measurable (insideRadius k r H) := by
  unfold insideRadius
  fun_prop

theorem slab_iff_inside (hr : 0 < r) (hs : 0 < s) {p : P r s}
    (hp : p ∈ sectionOf hr hs (diagonalDomain D₁ D₂))
    (B : QuotientLattices r k) (H₁ H₂ : ℝ) :
    p ∈ slab (insideEquiv r s k B) H₁ H₂ ↔ |(tl p).det|⁻¹ ≤ H₂ ∧
      kimHeight B.val (radialFrames hr hs p).2.1 ≤ insideRadius k r H₁ (|(tl p).det|⁻¹) := by
  change kimHeight (B.val.map (front r s)) p.val ≤ H₁ ∧
    kimHeight (baseLattice r s) p.val ≤ H₂ ↔ _
  rw [base_height,abs_tl_inverse,front_height,inside_height_exp hr hs p hp.1.1 B.val,
    B.property.2,and_comm,insideRadius,le_div_iff₀ (Real.exp_pos _),mul_comm]

theorem fibre_sum_on_section (hr : 0 < r) (hs : 0 < s) {p : P r s}
    (hp : p ∈ sectionOf hr hs (diagonalDomain D₁ D₂))
    (k : ℕ) (H₁ H₂ : ℝ) :
    (∑' G : Inner r s k, (slab G H₁ H₂).indicator (fun _ => (1:ℝ≥0∞)) p) =
      if |(tl p).det|⁻¹ ≤ H₂ then
        quotientCount k (insideRadius k r H₁ (|(tl p).det|⁻¹)) (radialFrames hr hs p).2.1
      else 0 := by
  classical
  rw [← (insideEquiv r s k).tsum_eq]
  by_cases h : |(tl p).det|⁻¹ ≤ H₂
  · rw [if_pos h,quotientCount]
    apply tsum_congr
    intro B
    simp only [Set.indicator,slab_iff_inside hr hs hp,h,true_and]
  · rw [if_neg h]
    simp [Set.indicator,slab_iff_inside hr hs hp,h]

end LottTheorems.Simplex.Kim.Inside

