import LottTheorems.Simplex.Orthogonality
import LottTheorems.Simplex.CountTelescope
import LottTheorems.Simplex.ScaleParameters
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The major/minor arc partition and the mixed-term bound in Section 9 -/
namespace LottTheorems.Simplex
open Finset MeasureTheory UnitAddTorus
noncomputable section

/-- Simultaneous rational major arcs on the edge torus. The quotient norm is the
absolute distance to the nearest integer, so the coordinate bound is ||qβₑ||≤Q/R². -/
def torusMajorArcs {K : ℕ} (Q R : ℝ) : Set (UnitAddTorus (SimplexEdge K)) :=
  ⋃ q : ℕ, ⋃ (_ : 0 < q ∧ (q:ℝ) ≤ Q), ⋂ e : SimplexEdge K,
    {β | ‖q • β e‖ ≤ Q/R^2}

theorem measurableSet_torusMajorArcs {K : ℕ} (Q R : ℝ) :
    MeasurableSet (torusMajorArcs (K := K) Q R) := by
  classical
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iInter
  intro e
  apply IsClosed.measurableSet
  exact isClosed_le (by fun_prop) continuous_const

/-- The Fourier integrand before dividing by R², exactly as in (5.4). -/
def countIntegrand {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (F : Fin K → Point d → ℝ) (β : UnitAddTorus (SimplexEdge K)) : ℂ :=
  (∑ n ∈ Ico (R^2) (2*R^2), mFourier (-(fun e ↦ (n:ℤ)*edgeDistance Δ e)) β) *
    ∑ z ∈ Fintype.piFinset (fun _ : Fin K ↦ box d N),
      mFourier (edgeDistance z) β * ∏ i, (F i (z i):ℂ)

def arcContribution {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ) (F : Fin K → Point d → ℝ)
    (s : Set (UnitAddTorus (SimplexEdge K))) : ℂ :=
  (∫ β in s, countIntegrand Δ N R F β) / (R:ℂ)^2

/-- The actual weighted configuration count splits at the simultaneous major arcs. -/
theorem weightedCount_eq_major_add_minor {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (F : Fin K → Point d → ℝ) (Q : ℝ) :
    (weightedCount Δ N R F : ℂ) = arcContribution Δ N R F (torusMajorArcs Q R) +
      arcContribution Δ N R F (torusMajorArcs Q R)ᶜ := by
  have h : Continuous (countIntegrand Δ N R F) := by
    classical
    apply Continuous.mul
    · exact continuous_finsetSum _ (fun n _ ↦ (mFourier _).continuous)
    · exact continuous_finsetSum _ (fun z _ ↦ (mFourier _).continuous.mul continuous_const)
  rw [weightedCount_eq_fourier_integral, arcContribution, arcContribution, ← add_div,
    integral_add_compl (measurableSet_torusMajorArcs Q R) (integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ))]
  rfl

/-- Combining the major and minor estimates for the K mixed inputs gives (9.1). -/
theorem count_comparison_of_arc_bounds {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (A : Finset (Point d)) (α Q ε : ℝ)
    (hmajor : ∀ j < K, ‖arcContribution Δ N R
      (balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j) (torusMajorArcs Q R)‖ ≤ ε)
    (hminor : ∀ j < K, ‖arcContribution Δ N R
      (balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j) (torusMajorArcs Q R)ᶜ‖ ≤ ε) :
    |weightedCount Δ N R (fun _ ↦ indicatorWeight A) - α^K * weightedCount Δ N R (fun _ _ ↦ 1)|
      ≤ K*(ε+ε) := by
  apply weightedCount_comparison_of_term_bounds
  intro j hj
  let F : Fin K → Point d → ℝ := balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j
  change |weightedCount Δ N R F| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, weightedCount_eq_major_add_minor Δ N R F Q]
  exact (norm_add_le _ _).trans (add_le_add (hmajor j hj) (hminor j hj))

/-- The low/high t summation in (9.7). A measure on the disjoint union of major-arc
parameters simultaneously encodes the sum over primitive numerators and the θ-integrals. -/
theorem major_weighted_integral_split {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f w t : X → ℝ) {H γ ε C : ℝ} (hH : 0 < H) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hw : ∀ x, 0 ≤ w x) (ht : ∀ x, 1 ≤ t x)
    (hlo : ∀ x, t x ≤ H → f x ≤ ε*(t x)^γ*w x)
    (hhi : ∀ x, H < t x → f x ≤ C*(t x)^(γ/2)*w x)
    (hf : Integrable f μ) (hint : Integrable (fun x ↦ (t x)^γ*w x) μ) :
    (∫ x, f x ∂μ) ≤ (ε+C*H^(-(γ/2))) * ∫ x, (t x)^γ*w x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono hf (hint.const_mul _)
  intro x
  have htw : 0 ≤ (t x)^γ*w x := mul_nonneg (Real.rpow_nonneg (by linarith [ht x]) _) (hw x)
  by_cases hx : t x ≤ H
  · calc
      _ ≤ _ := hlo x hx
      _ = ε*((t x)^γ*w x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC (Real.rpow_pos_of_pos hH (-(γ/2))).le]) htw
  · calc
      _ ≤ _ := hhi x (lt_of_not_ge hx)
      _ ≤ C*(H^(-(γ/2))*(t x)^γ)*w x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cutoff_tail_weight hH (le_of_not_ge hx) hγ) hC) (hw x)
      _ = (C*H^(-(γ/2)))*((t x)^γ*w x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) htw

end
end LottTheorems.Simplex
