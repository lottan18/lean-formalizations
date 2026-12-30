import LottTheorems.Simplex.AnalyticKernel
import LottTheorems.Simplex.AnalyticArc
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Choice of representatives for the edge torus in §7 -/

namespace LottTheorems.Simplex
open CircleMethod

/-- The one-edge matrix is well-defined modulo integer shifts of ξ. -/
theorem oneEdgeKernel_add_int (P : ℕ) (ξ : ℝ) (m : ℤ) :
    oneEdgeKernel P (ξ + m) = oneEdgeKernel P ξ := by
  apply Matrix.ext
  intro i j
  change stdExp ((ξ + m) * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1)) =
    stdExp (ξ * ((i.val : ℝ)+1) * ((j.val : ℝ)+1))
  rw [show (ξ + m) * ((i.val : ℝ)+1) * ((j.val : ℝ)+1) =
      ξ*((i.val : ℝ)+1)*((j.val : ℝ)+1) + ((m*((i.val : ℤ)+1)*((j.val : ℤ)+1) : ℤ) : ℝ)
      by push_cast; ring, stdExp_add_intCast]

/-- Membership in the simultaneous major arcs is independent of the choice
of the real representative of each coordinate of the edge torus. -/
theorem jointMajorArc_add_int {L : ℕ} (Q R : ℝ) (β : Fin L → ℝ) (m : Fin L → ℤ) :
    JointMajorArc Q R (fun e ↦ β e + m e) ↔ JointMajorArc Q R β := by
  have he (q : ℕ) (e : Fin L) : Real.distInt ((q : ℝ) * (β e + m e)) =
      Real.distInt ((q : ℝ)*β e) := by
    rw [mul_add, show (q : ℝ) * (m e : ℝ) = ((q * m e : ℤ) : ℝ) by push_cast; rfl,
      Real.distInt_add_intCast]
  simp only [JointMajorArc, he]

end LottTheorems.Simplex
