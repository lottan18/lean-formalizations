import LottTheorems.Simplex.Count
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! §5.1. Fourier orthogonality on the torus with one coordinate per edge. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate

abbrev SimplexEdge (K : ℕ) := {e : Fin K × Fin K // e.1 < e.2}

def edgeDistance {K d : ℕ} (z : Fin K → Point d) (e : SimplexEdge K) : ℤ :=
  sqDist (z e.1.1) (z e.1.2)

theorem edgeDistance_scale_iff {K d : ℕ} (z Δ : Fin K → Point d) (n : ℕ) :
    edgeDistance z = (fun e => (n:ℤ) * edgeDistance Δ e) ↔
      ∀ i j, sqDist (z i) (z j) = (n:ℤ)*sqDist (Δ i) (Δ j) := by
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact congrFun h ⟨(i,j),hij⟩
    · simp
    · rw [sqDist_comm (z i), sqDist_comm (Δ i)]
      exact congrFun h ⟨(j,i),hji⟩
  · exact fun h => funext fun e => h _ _

/-- Orthogonality for the true torus measure, including the zero frequency. -/
theorem integral_edgePhase {E : Type*} [Fintype E] (v w : E → ℤ) :
    (∫ β : UnitAddTorus E, mFourier (v-w) β) = if v = w then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := E))) w v
  have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  change (∫ β : UnitAddTorus E, mFourier (v-w) β ∂Measure.pi (fun _ : E => (volume : Measure UnitAddCircle))) = _
  rw [hhaar]
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  change (∫ β : UnitAddTorus E, mFourier (v-w) β) = _
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add, sub_eq_add_neg,
    eq_comm (a := w) (b := v)] using h

/-- Orthogonality detects exactly the pairwise distance conditions of the lattice count. -/
theorem configuration_sum_eq_integral {K d : ℕ} (Δ : Fin K → Point d) (N n : ℕ)
    (H : (Fin K → Point d) → ℂ) :
    ∑ z ∈ configurationTuples Δ N n, H z =
      ∫ β : UnitAddTorus (SimplexEdge K),
        ∑ z ∈ Fintype.piFinset (fun _ : Fin K => box d N),
        mFourier (edgeDistance z - fun e => (n:ℤ) * edgeDistance Δ e) β * H z := by
  classical
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const, integral_edgePhase, edgeDistance_scale_iff]
    rw [configurationTuples, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    split <;> simp_all
  · intro z hz
    exact (integrableOn_univ.mp (((mFourier _).continuous.mul continuous_const).continuousOn.integrableOn_compact isCompact_univ))

/-- The multilinear circle-method identity before splitting into major and minor arcs. -/
theorem weightedCount_eq_fourier_integral {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (F : Fin K → Point d → ℝ) :
    (weightedCount Δ N R F : ℂ) =
      (∫ β : UnitAddTorus (SimplexEdge K),
        (∑ n ∈ Ico (R^2) (2*R^2), mFourier (-(fun e => (n:ℤ)*edgeDistance Δ e)) β) *
        ∑ z ∈ Fintype.piFinset (fun _ : Fin K => box d N),
          mFourier (edgeDistance z) β * ∏ i, (F i (z i):ℂ)) / (R:ℂ)^2 := by
  classical
  unfold weightedCount
  push_cast
  congr 1
  simp_rw [configuration_sum_eq_integral]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with β
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [sub_eq_add_neg,mFourier_add]
    ring
  · intro n hn
    apply integrable_finsetSum
    intro z hz
    exact (integrableOn_univ.mp (((mFourier _).continuous.mul continuous_const).continuousOn.integrableOn_compact isCompact_univ))

end
end LottTheorems.Simplex
