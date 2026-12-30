import LottTheorems.Simplex.GramShape
import LottTheorems.Simplex.Orthogonality
import Mathlib.Analysis.Normed.Operator.Basic

/-! A chart for the real distance map, with bounds independent of the mesh size. -/
namespace LottTheorems.Simplex
noncomputable section

abbrev RealVertices (K d : ℕ) := Fin K → Fin d → ℝ
abbrev FreeCoordinates (K d : ℕ) := Fin (K*d-K.choose 2) → ℝ

def realDistances {K d : ℕ} (x : RealVertices K d) (e : SimplexEdge K) : ℝ :=
  ∑ j, (x e.val.1 j - x e.val.2 j)^2

def realTarget {K d : ℕ} (Δ : Fin K → Point d) (s : ℝ) (e : SimplexEdge K) : ℝ :=
  s * (edgeDistance Δ e : ℝ)

def HasRealChart {K d : ℕ} (Δ : Fin K → Point d) : Prop :=
  ∃ B : ℕ, 1 < B ∧ ∃ a : ℝ, 0 < a ∧
    ∃ P : RealVertices K d →L[ℝ] FreeCoordinates K d, ∃ y : FreeCoordinates K d,
      ∀ s : ℝ, |s - (3:ℝ)/(2*(B:ℝ)^2)| ≤ a →
      ∀ v : SimplexEdge K → ℝ, ‖v‖ ≤ a →
      ∀ w : FreeCoordinates K d, ‖w‖ ≤ a →
      ∃ x : RealVertices K d, (∀ i j, a ≤ x i j ∧ x i j ≤ 1-a) ∧
        realDistances x = realTarget Δ s + v ∧ P x = y + w

end
end LottTheorems.Simplex
