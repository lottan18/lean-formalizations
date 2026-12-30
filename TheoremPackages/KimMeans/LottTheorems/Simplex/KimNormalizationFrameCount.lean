import LottTheorems.Simplex.KimNormalizationFrameRadius
import LottTheorems.Simplex.KimClassification

/-! # The single count in the quotient

Count primitive rank-k sublattices of a unimodular s-dimensional
lattice. The height varies with the first determinant, so we prove
joint measurability in the height and the frame. -/

noncomputable section
open MeasureTheory Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s k : ℕ}

instance countableQuotientLattices (s k : ℕ) : Countable (QuotientLattices s k) :=
  (fibreEquiv 1 s k).injective.countable

theorem quotient_nonempty (hk : k ≤ s) : Nonempty (QuotientLattices s k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ⟨⟨baseLattice k t,by rw [base_eq]; exact integerPoints_primitive _,base_rank k t⟩⟩

def quotientCount (k : ℕ) (H : ℝ) (d : RealSL s) : ℝ≥0∞ :=
  ∑' B : QuotientLattices s k, if kimHeight B.val d ≤ H then 1 else 0

theorem measurable_quotientCount (k s : ℕ) :
    Measurable (fun z : ℝ × RealSL s => quotientCount k z.1 z.2) := by
  unfold quotientCount
  refine Measurable.tsum fun B => ?_
  exact Measurable.ite
    (measurableSet_le ((continuous_kimHeight B.val).measurable.comp measurable_snd) measurable_fst)
    measurable_const measurable_const

theorem measurable_quotientCount_radius (k s : ℕ) (H : ℝ) :
    Measurable (fun z : ℝ × RealSL s => quotientCount k (quotientRadius k s H z.1) z.2) :=
  (measurable_quotientCount k s).comp
    (((measurable_quotientRadius k s H).comp measurable_fst).prodMk measurable_snd)

def quotientIntegral (D : Set (RealSL s)) (k : ℕ) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ d in D, quotientCount k H d ∂haarMeasure s

end LottTheorems.Simplex.Kim
