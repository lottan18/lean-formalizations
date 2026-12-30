import LottTheorems.Simplex.CutEdge
import LottTheorems.Simplex.AnalyticKernel

/-! The actual bilinear kernel and its distinguished crossing-edge bound.
The left and right vertices are listed with the chosen endpoints first. -/

noncomputable section
open scoped Classical
open Finset Fintype CircleMethod

namespace LottTheorems.Simplex

/-- The representative in {1,…,P}. -/
def cutCoordinate {P : ℕ} (x : Fin P) : ℝ := (x.val : ℝ) + 1

/-- One freely chosen coordinate followed by the other vertices of the cut. -/
def cutPoint {P s : ℕ} (x : (Fin s → Fin P) × Fin P) : Fin (s+1) → ℝ :=
  Fin.cons (cutCoordinate x.2) (fun i => cutCoordinate (x.1 i))

/-- The full one-dimensional oscillatory cut matrix on a nonempty rectangular
cut, using the indicated coordinates on {1,…,P}. -/
def bilinearCutKernel (P : ℕ) {s t : ℕ} (θ : Matrix (Fin (s+1)) (Fin (t+1)) ℝ) :
    Matrix ((Fin s → Fin P) × Fin P) ((Fin t → Fin P) × Fin P) ℂ := fun x y =>
  stdExp (∑ i, ∑ j, θ i j * cutPoint x i * cutPoint y j)

/-- Lemma 6.3, with the chosen edge numbered (0,0) and the remaining
vertices arbitrary. Reordering vertices therefore covers every crossing edge. -/
theorem bilinearCutKernel_one_edge (P : ℕ) {s t : ℕ}
    (θ : Matrix (Fin (s+1)) (Fin (t+1)) ℝ) :
    cutOpNorm (bilinearCutKernel P θ) ≤
      Real.sqrt ((P : ℝ)^s * (P : ℝ)^t) * cutOpNorm (oneEdgeKernel P (θ 0 0)) := by
  let left (w : Fin s → Fin P) (z : Fin t → Fin P) (x : Fin P) :=
    ∑ j : Fin t, θ 0 j.succ * cutCoordinate x * cutCoordinate (z j)
  let right (w : Fin s → Fin P) (z : Fin t → Fin P) (y : Fin P) :=
    (∑ i : Fin s, θ i.succ 0 * cutCoordinate (w i) * cutCoordinate y) +
    ∑ i : Fin s, ∑ j : Fin t, θ i.succ j.succ * cutCoordinate (w i) * cutCoordinate (z j)
  have h (x : (Fin s → Fin P) × Fin P) (y : (Fin t → Fin P) × Fin P) :
      bilinearCutKernel P θ x y =
        stdExp (left x.1 y.1 x.2) * oneEdgeKernel P (θ 0 0) x.2 y.2 *
        stdExp (right x.1 y.1 y.2) := by
    simp only [bilinearCutKernel, oneEdgeKernel, ← stdExp_add]
    congr 1
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (n := t), cutPoint, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_add_distrib]
    dsimp [left, right, cutCoordinate]
    ring
  have he : bilinearCutKernel P θ = (fun x y =>
      stdExp (left x.1 y.1 x.2) * oneEdgeKernel P (θ 0 0) x.2 y.2 *
      stdExp (right x.1 y.1 y.2) : Matrix _ _ ℂ) := funext fun x => funext (h x)
  rw [he]
  simpa using cutOpNorm_one_edge_le (oneEdgeKernel P (θ 0 0))
    (fun w z x => stdExp (left w z x)) (fun w z y => stdExp (right w z y))
    (fun _ _ _ => norm_stdExp _) (fun _ _ _ => norm_stdExp _)

end LottTheorems.Simplex
