import SimplexDensity.Moment
import SimplexDensity.CutOperator

/-!
# The rectangular moment and its precise remaining integer-count input

The trace reduction and normalization are proved. `IntegerOrthogonalityBound`
states the appendix's uniform counting estimate; it is not asserted here.
-/

noncomputable section
open MeasureTheory
namespace SimplexDensity

def IntegerOrthogonalityBound : Prop :=
  ∀ s t n : ℕ, 0 < s → 0 < t → 2 * max s t ≤ n → s + t < n →
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R →
      (Trace.orthogonalPairCount R s t n : ℝ) ≤
        C * (R : ℝ) ^ (n * (s + t) - 2 * s * t)

theorem normalized_moment_of_count {R s t n : ℕ} {C : ℝ}
    (hR : 0 < R) (hexp : 2 * s * t ≤ n * (s + t))
    (hcount : (Trace.orthogonalPairCount R s t n : ℝ) ≤
      C * (R : ℝ) ^ (n * (s + t) - 2 * s * t)) :
    (∫ θ : UnitAddTorus (Fin s × Fin t),
      CutOperator.normalizedRectangularNorm R s t θ ^ (2 * (n + 1))
      ∂torusMeasure (Fin s × Fin t)) ≤ C / (R : ℝ) ^ (2 * s * t) := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hden : 0 < (R : ℝ) ^ ((s + t) * (n + 1)) := pow_pos hRp _
  have hraw := Trace.integral_norm_pow_le_orthogonalPairCount R s t n
  change (∫ θ : UnitAddTorus (Fin s × Fin t),
    ‖CutOperator.rectangularOperator R s t θ‖ ^ (2 * (n + 1))
    ∂torusMeasure (Fin s × Fin t)) ≤ _ at hraw
  have hraw' := hraw.trans
    (mul_le_mul_of_nonneg_right hcount (pow_nonneg hRp.le (s + t)))
  have hnormal : (Real.sqrt ((R : ℝ) ^ (s + t))) ^ (2 * (n + 1)) =
      (R : ℝ) ^ ((s + t) * (n + 1)) := by
    rw [pow_mul, Real.sq_sqrt (pow_nonneg hRp.le _), ← pow_mul]
  simp only [CutOperator.normalizedRectangularNorm, div_pow, hnormal]
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hraw' hden.le).trans_eq
  apply (div_eq_div_iff hden.ne' (pow_pos hRp (2 * s * t)).ne').mpr
  have he : n * (s + t) - 2 * s * t + (s + t) + 2 * s * t =
      (s + t) * (n + 1) := by
    rw [show (s + t) * (n + 1) = n * (s + t) + (s + t) by ring]
    omega
  calc
    C * (R : ℝ) ^ (n * (s + t) - 2 * s * t) * R ^ (s + t) * R ^ (2 * s * t) =
        C * (R : ℝ) ^ (n * (s + t) - 2 * s * t + (s + t) + 2 * s * t) := by
      simp only [pow_add]
      ring
    _ = C * (R : ℝ) ^ ((s + t) * (n + 1)) := by rw [he]

/-- The manuscript's high moment for every balanced cut, reduced to the
specific integer-matrix theorem in the appendix. -/
theorem rectangular_moment_of_integer_orthogonality (h : IntegerOrthogonalityBound)
    {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hbal₁ : s ≤ t + 1) (hbal₂ : t ≤ s + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R →
      (∫ θ : UnitAddTorus (Fin s × Fin t),
        CutOperator.normalizedRectangularNorm R s t θ ^ (2 * (s + t) + 4)
        ∂torusMeasure (Fin s × Fin t)) ≤ C / (R : ℝ) ^ (2 * s * t) := by
  obtain ⟨C, hC, hc⟩ := h s t (s + t + 1) hs ht (by omega) (by omega)
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hexp : 2 * s * t ≤ (s + t + 1) * (s + t) := by nlinarith
  have hm := normalized_moment_of_count hR hexp (hc R hR)
  simpa only [show 2 * (s + t + 1 + 1) = 2 * (s + t) + 4 by omega] using hm

end SimplexDensity
