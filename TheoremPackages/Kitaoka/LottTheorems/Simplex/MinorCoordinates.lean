import LottTheorems.Simplex.AnalyticMoment
import LottTheorems.Simplex.AnalyticEdgeEquiv
import LottTheorems.Simplex.AnalyticMinorIntegral
import LottTheorems.Simplex.CutTorusEdge
import LottTheorems.Simplex.PhaseMatrix

/-! Coordinates for the normalized cuts of the actual Fourier phase in §7. -/
namespace LottTheorems.Simplex
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section

/-- Edge relabeling from sorted pairs to two-element sets. -/
def minorUnordered (K : ℕ) : UnitAddTorus (SimplexEdge K) ≃ᵐ
    UnitAddTorus (UnorderedSimplexEdge K) :=
  MeasurableEquiv.piCongrLeft (fun _ => UnitAddCircle) (orderedEdgeEquiv K)

theorem minorUnordered_preserving (K : ℕ) :
    MeasurePreserving (minorUnordered K) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => UnitAddCircle) (orderedEdgeEquiv K)

theorem minorUnordered_apply {K : ℕ} (β : UnitAddTorus (SimplexEdge K))
    (e : UnorderedSimplexEdge K) : minorUnordered K β e = β ((orderedEdgeEquiv K).symm e) := by
  obtain ⟨a,rfl⟩ := (orderedEdgeEquiv K).surjective e
  rw [Equiv.symm_apply_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

def minorNorm {K : ℕ} (N : ℕ) (β : UnitAddTorus (SimplexEdge K)) (C : BalancedCut K) : ℝ :=
  analyticCutNorm N C (minorUnordered K β)

/-- Real representatives with precisely the coefficient −2 from squared distance. -/
def minorRect {K : ℕ} (C : BalancedCut K) (θ : SimplexEdge K → ℝ)
    (e : Fin (K/2) × Fin (K-K/2)) : ℝ :=
  -2 * θ ((orderedEdgeEquiv K).symm (cutRectIndices C e).val)

theorem minorNorm_real {K : ℕ} (N : ℕ) (β : UnitAddTorus (SimplexEdge K)) (C : BalancedCut K) :
    minorNorm N β C = normalizedTorusCutNorm N
      (fun e => (minorRect C (fun i => edgeRepresentative (β i)) e : UnitAddCircle)) := by
  unfold minorNorm analyticCutNorm
  apply congrArg (normalizedTorusCutNorm N)
  funext e
  let z := fun i : ↥(cutCoordinates C) => minorUnordered K β i.val
  have hr : MeasurableEquiv.piCongrLeft (fun _ => UnitAddCircle)
      (cutRectIndices C).symm z e = z (cutRectIndices C e) := by
    obtain ⟨i,rfl⟩ := (cutRectIndices C).symm.surjective e
    rw [Equiv.apply_symm_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  unfold cutRectFrequency
  rw [Pi.smul_apply,hr]
  simp only [z,minorUnordered_apply,minorRect]
  have hz (x : UnitAddCircle) :
      ((-2 : ℤ) • x) = ((-2 * edgeRepresentative x : ℝ) : UnitAddCircle) := by
    have h := AddCircle.coe_zsmul (p := (1:ℝ)) (x := edgeRepresentative x) (n := (-2:ℤ))
    simpa only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, edgeRepresentative,
      AddCircle.coe_equivIco] using h.symm
  exact hz _

private theorem single_edge {s t : ℕ} (N : ℕ) [NeZero N] (θ : Fin s × Fin t → ℝ)
    (i : Fin s) (j : Fin t) :
    normalizedTorusCutNorm N (fun e => (θ e : UnitAddCircle)) ≤
      cutOpNorm (oneEdgeKernel N (θ (i,j))) / N := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    cases t with
    | zero => exact Fin.elim0 j
    | succ t => exact normalizedTorusCutNorm_one_edge N θ i j

/-- A crossing edge in the original labeling controls the entire normalized cut. -/
theorem minorNorm_one_edge {K : ℕ} (N : ℕ) [NeZero N] (β : UnitAddTorus (SimplexEdge K))
    (e : SimplexEdge K) (C : BalancedCut K) (he : orderedEdgeEquiv K e ∈ cutCoordinates C) :
    minorNorm N β C ≤ cutOpNorm (oneEdgeKernel N (-2*edgeRepresentative (β e))) / N := by
  obtain ⟨⟨i,j⟩,hij⟩ := (cutRectIndices C).surjective ⟨orderedEdgeEquiv K e, he⟩
  rw [minorNorm_real]
  refine (single_edge N _ i j).trans_eq ?_
  simp only [minorRect, hij, Equiv.symm_apply_apply]

end
end LottTheorems.Simplex
