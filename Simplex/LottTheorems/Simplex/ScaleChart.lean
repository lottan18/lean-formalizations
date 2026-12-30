import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Real-coordinate integration charts on the edge torus -/

namespace LottTheorems.Simplex
noncomputable section
open Set MeasureTheory

/-- A coordinatewise closed box in the displacement variable θ. -/
def angleBox {E : Type*} (r : ℝ) : Set (E → ℝ) := {θ | ∀ i, |θ i| ≤ r}

/-- The closed torus box of radius r around a rational center (or any center). -/
def torusChart {E : Type*} (center : UnitAddTorus E) (r : ℝ) : Set (UnitAddTorus E) :=
  {β | ∀ i, ‖β i - center i‖ ≤ r}

theorem measurableSet_angleBox {E : Type*} [Fintype E] (r : ℝ) :
    MeasurableSet (angleBox (E:=E) r) := by
  rw [angleBox, setOf_forall]
  exact MeasurableSet.iInter (fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet)

theorem measurableSet_torusChart {E : Type*} [Fintype E] (a : UnitAddTorus E) (r : ℝ) :
    MeasurableSet (torusChart a r) := by
  rw [torusChart, setOf_forall]
  exact MeasurableSet.iInter (fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet)

private theorem integral_torus_preimage {E V : Type*} [Fintype E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : UnitAddTorus E → V) (a : E → ℝ) :
    (∫ β : UnitAddTorus E, f β) =
      ∫ θ in {θ : E → ℝ | ∀ i, θ i ∈ Ioc (a i) (a i+1)}, f (fun i ↦ θ i) := by
  have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T:=1))
  change (∫ β : UnitAddTorus E, f β ∂Measure.pi (fun _ : E ↦ (volume : Measure UnitAddCircle))) = _
  rw [hhaar]
  exact UnitAddTorus.integral_preimage f a

/-- On a box narrower than a full period, Haar integration is exactly Euclidean
integration in the real displacement coordinates, including boxes that wrap at 0. -/
theorem integral_torusChart {E V : Type*} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : UnitAddTorus E → V) (a : UnitAddTorus E) {r : ℝ} (hr : r < 1/2) :
    (∫ β in torusChart a r, F β) =
      ∫ θ in angleBox r, F ((fun i ↦ (θ i : UnitAddCircle)) + a) := by
  classical
  let P := {θ : E → ℝ | ∀ i, θ i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)}
  have hP : MeasurableSet P := MeasurableSet.univ_pi' (fun _ ↦ measurableSet_Ioc)
  have hsub : angleBox (E:=E) r ⊆ P := by
    intro θ hθ i
    obtain ⟨h1,h2⟩ := abs_le.mp (hθ i)
    exact ⟨by linarith, by linarith⟩
  let phi (θ : E → ℝ) : UnitAddTorus E := fun i ↦ θ i
  have hmem (θ : E → ℝ) (hθ : θ ∈ P) : phi θ+a ∈ torusChart a r ↔ θ ∈ angleBox r := by
    have he (i : E) : ‖(θ i : UnitAddCircle)‖ = |θ i| := by
      apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2
      rw [abs_one, abs_le]
      obtain ⟨h1,h2⟩ := hθ i
      exact ⟨by linarith, by linarith⟩
    simp only [torusChart, angleBox, mem_setOf_eq, Pi.add_apply, add_sub_cancel_right, phi, he]
  let G := (torusChart a r).indicator F
  calc
    _ = ∫ β, G β := (integral_indicator (measurableSet_torusChart a r)).symm
    _ = ∫ β, G (β+a) := (integral_add_right_eq_self G a).symm
    _ = ∫ θ in P, G (phi θ+a) := integral_torus_preimage (fun β ↦ G (β+a)) (fun _ ↦ -(1/2))
    _ = ∫ θ in P, (angleBox r).indicator (fun θ ↦ F (phi θ+a)) θ := by
      apply setIntegral_congr_fun hP
      intro θ hθ
      by_cases h : θ ∈ angleBox r
      · simp [G, h, (hmem θ hθ).2 h]
      · simp [G, h, (hmem θ hθ).not.mpr h]
    _ = _ := by rw [setIntegral_indicator (measurableSet_angleBox r), inter_eq_right.mpr hsub]

end
end LottTheorems.Simplex
