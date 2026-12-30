import LottTheorems.Simplex.KimRefold
import LottTheorems.Simplex.KimParabolicDomain

/-! One parabolic constant for every upper rank and every height.
The formula unfolds the first member while retaining the sum over
all second members in the quotient, as in Kim §5. -/
open MeasureTheory Set SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

def cellDomain (hr : 0 < r) (hs : 0 < s) (D₁ : Set (RealSL r)) (D₂ : Set (RealSL s)) :=
  sectionOf hr hs (diagonalDomain D₁ D₂)

theorem reduction (hr : 0 < r) (hs : 0 < s) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      ∀ {b : ℕ} (_F : Fibre r s b) {D : Set (RealSL (r+s))}
        {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)},
        MeasurableSet D → KimDomain D →
        MeasurableSet D₁ → KimDomain D₁ → MeasurableSet D₂ → KimDomain D₂ →
        ∀ H₁ H₂ : ℝ, (∫⁻ x in D,
          transportedFlagCount (inverseFrame x).toContinuousLinearMap r b H₁ H₂
            ∂haarMeasure (r+s)) =
          c * ∑' G : Fibre r s b, parabolicMeasure hr hs
            (slab G H₁ H₂ ∩ cellDomain hr hs D₁ D₂) := by
  have hw : plane r s ≠ ⊤ := by
    intro h
    have eq := plane_rank r s
    rw [h,finrank_top,show Module.finrank ℝ (Ambient (r+s)) = r+s from
      finrank_euclideanSpace_fin] at eq
    omega
  let _ : CompactSpace (rotation (r+s)) :=
    isCompact_iff_compactSpace.mp (rotation_compact _)
  have : BorelSpace (rotation (r+s)) :=
    inferInstanceAs (BorelSpace (Subtype (· ∈ rotation (r+s))))
  let U : TopologicalSpace.PositiveCompacts (rotation (r+s)) := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure (Measure.haarMeasure U) := ⟨Measure.haarMeasure_self⟩
  obtain ⟨c,hc,ht,h⟩ := compact_slices _ _ (parabolic_closed _) (rotation_compact _)
    (decomposition _ hw) (haarMeasure _) (parabolicMeasure hr hs) (Measure.haarMeasure U)
  refine ⟨c,hc,ht,?_⟩
  intro b F D D₁ D₂ hd td h₁ t₁ h₂ t₂ H₁ H₂
  obtain ⟨Q,hq,tq,hu⟩ := kim_unfold hd td hr F.val
  obtain ⟨E,he,te,hf⟩ := refold hr F (parabolicMeasure hr hs)
    (measurable_sectionOf hr hs (measurable_diagonalDomain h₁ h₂))
    (parabolic_transversal hr hs t₁ t₂)
  unfold cellDomain
  rw [hu,← hf]
  exact h (stabilizerHom F) Q E _ hq he (measurable_kimWindow _ _ _) tq te
    (window_left F.val H₁ H₂) (window_right F.val H₁ H₂)

end LottTheorems.Simplex.Kim
end
