import LottTheorems.Simplex.ScaleArcs
import LottTheorems.Simplex.AnalyticArc
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Real representatives of the simultaneous major arcs in Sections 7 and 9 -/
namespace LottTheorems.Simplex

/-- Pulling the torus major arcs back by any edge enumeration recovers precisely the
simultaneous denominator predicate used by the minor-arc estimates. -/
theorem mem_torusMajorArcs_iff_jointMajorArc {K L : ℕ} (idx : Fin L ≃ SimplexEdge K)
    (β : Fin L → ℝ) (Q R : ℝ) :
    (fun e ↦ (β (idx.symm e) : UnitAddCircle)) ∈ torusMajorArcs Q R ↔ JointMajorArc Q R β := by
  have hnorm (q : ℕ) (x : ℝ) : ‖q • (x : UnitAddCircle)‖ = Real.distInt (q*x) := by
    rw [← AddCircle.coe_nsmul, UnitAddCircle.norm_eq, nsmul_eq_mul]
    rfl
  simp only [torusMajorArcs, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq, hnorm,
    JointMajorArc]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq.1, hq.2, fun e ↦ by simpa using h (idx e)⟩
  · rintro ⟨q, hq, hqQ, h⟩
    exact ⟨q, ⟨hq, hqQ⟩, fun e ↦ h (idx.symm e)⟩

end LottTheorems.Simplex
