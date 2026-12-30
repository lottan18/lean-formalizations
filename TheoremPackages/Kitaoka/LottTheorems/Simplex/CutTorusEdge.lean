import LottTheorems.Simplex.CutMoment
import LottTheorems.Simplex.CutBilinear
import LottTheorems.Simplex.CutPower

/-! Lemma 6.3 on arbitrary crossing edges, for the same torus kernel used
in the moment estimate. -/

namespace LottTheorems.Simplex
noncomputable section
open Fintype Finset
open scoped Classical

private def vertexChart {P s : ℕ} (i : Fin (s+1)) :
    ((Fin s → Fin P) × Fin P) ≃ (Fin (s+1) → Fin P) :=
  ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (s+1) => Fin P))).trans
    ((Equiv.swap 0 i).arrowCongr (Equiv.refl (Fin P)))

private theorem vertexChart_coordinate {P s : ℕ} (i : Fin (s+1))
    (x : (Fin s → Fin P) × Fin P) (k : Fin (s+1)) :
    cutCoordinate (vertexChart i x (Equiv.swap 0 i k)) = cutPoint x k := by
  have h : vertexChart i x (Equiv.swap 0 i k) = (Fin.cons x.2 x.1 : Fin (s+1) → Fin P) k := by
    simp [vertexChart, Equiv.arrowCongr]
  rw [h]
  cases k using Fin.cases <;> simp [cutPoint]

/-- The distinguished crossing edge can be chosen anywhere in the cut.
Each torus frequency is supplied by any real representative. -/
theorem torusCutKernel_one_edge {s t : ℕ} (P : ℕ)
    (θ : Fin (s+1) × Fin (t+1) → ℝ) (i : Fin (s+1)) (j : Fin (t+1)) :
    cutOpNorm (torusCutKernel P (fun e => (θ e : UnitAddCircle))) ≤
      Real.sqrt ((P : ℝ)^s * (P : ℝ)^t) * cutOpNorm (oneEdgeKernel P (θ (i,j))) := by
  let a := Equiv.swap 0 i
  let b := Equiv.swap 0 j
  let A (k : Fin (s+1)) (l : Fin (t+1)) := θ (a k,b l)
  let K := torusCutKernel P (fun e => (θ e : UnitAddCircle))
  have he : (fun x y => K (vertexChart i x) (vertexChart j y) : Matrix _ _ ℂ) =
      bilinearCutKernel P A := by
    funext x y
    dsimp only [K]
    rw [torusCutKernel_real]
    unfold bilinearCutKernel
    congr 1
    let F (e : Fin (s+1) × Fin (t+1)) :=
      θ e * cutCoordinate (vertexChart i x e.1) * cutCoordinate (vertexChart j y e.2)
    change (∑ e, F e) = _
    rw [← (a.prodCongr b).sum_comp F, Fintype.sum_prod_type]
    simp only [F, Equiv.prodCongr_apply, Prod.map_apply, a, b, vertexChart_coordinate, A]
  calc
    _ = cutOpNorm (bilinearCutKernel P A) := (cutOpNorm_reindex (vertexChart i) (vertexChart j) K).symm.trans (congrArg cutOpNorm he)
    _ ≤ _ := by simpa [A,a,b] using bilinearCutKernel_one_edge P A

/-- The normalized bound has no dependence on the number of other vertices. -/
theorem normalizedTorusCutNorm_one_edge {s t : ℕ} (P : ℕ) [NeZero P]
    (θ : Fin (s+1) × Fin (t+1) → ℝ) (i : Fin (s+1)) (j : Fin (t+1)) :
    normalizedTorusCutNorm P (fun e => (θ e : UnitAddCircle)) ≤
      cutOpNorm (oneEdgeKernel P (θ (i,j))) / P := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hs : 0 < Real.sqrt ((P : ℝ)^s * (P : ℝ)^t) := by positivity
  have he : Real.sqrt ((P : ℝ)^(s+1+(t+1))) =
      Real.sqrt ((P : ℝ)^s * (P : ℝ)^t) * P := by
    rw [show (P : ℝ)^(s+1+(t+1)) = ((P : ℝ)^s * (P : ℝ)^t) * (P : ℝ)^2 by
      rw [pow_add, pow_succ, pow_succ]; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
  rw [normalizedTorusCutNorm, he, div_le_div_iff₀ (mul_pos hs hp) hp]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right (torusCutKernel_one_edge P θ i j) hp.le

end
end LottTheorems.Simplex
