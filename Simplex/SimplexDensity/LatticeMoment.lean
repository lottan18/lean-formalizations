import SimplexDensity.LatticeCount
import SimplexDensity.HighMoment

/-!
# From concrete lattice estimates to the rectangular moment theorem

The only lattice input is the two-height primitive flag estimate. Saturation,
rank geometry, determinant duality and bounds, lattice point estimates,
dyadic summation and both zero-rank cases are proved.
-/

noncomputable section
open MeasureTheory

namespace SimplexDensity

/-- The remaining geometric estimates imply the exact counting input consumed
by the high-moment module. -/
theorem integerOrthogonalityBound_of_lattice_estimates
    (h : ∀ s t n : ℕ, 0 < s → 0 < t → 2 * max s t ≤ n → s + t < n →
      Nonempty (LatticeCount.MatrixLatticeEstimates n s t)) : IntegerOrthogonalityBound := by
  intro s t n hs ht hbal hn
  obtain ⟨E⟩ := h s t n hs ht hbal hn
  obtain ⟨C, hC, hc⟩ := LatticeCount.matrix_orthogonality_of_lattice_estimates E hn
    (by omega) (by omega)
  exact ⟨C, hC, fun R hR => hc R (Nat.succ_le_iff.mpr hR)⟩

/-- A fixed collection of geometric estimates directly yields the normalized
rectangular high moment at that dimension. -/
theorem normalized_moment_of_lattice_estimates {s t n : ℕ}
    (E : LatticeCount.MatrixLatticeEstimates n s t)
    (hn : s + t < n) (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R →
      (∫ θ : UnitAddTorus (Fin s × Fin t),
        CutOperator.normalizedRectangularNorm R s t θ ^ (2 * (n + 1))
        ∂torusMeasure (Fin s × Fin t)) ≤ C / (R : ℝ) ^ (2 * s * t) := by
  obtain ⟨C, hC, hc⟩ := LatticeCount.matrix_orthogonality_of_lattice_estimates E hn hs ht
  refine ⟨C, hC, ?_⟩
  intro R hR
  apply normalized_moment_of_count hR _ (hc R (Nat.succ_le_iff.mpr hR))
  nlinarith

end SimplexDensity
