import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Data.Matrix.Basic

namespace LottTheorems.Simplex

open CircleMethod

/-- The unnormalized one-edge cut operator on the indices 1,…,P. -/
noncomputable def oneEdgeKernel (P : ℕ) (ξ : ℝ) : Matrix (Fin P) (Fin P) ℂ :=
  fun i j ↦ stdExp (ξ * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))

end LottTheorems.Simplex
