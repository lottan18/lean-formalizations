import LottTheorems.Simplex.RealChartData
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The derivative of the edge-length-squared map has full row rank.
At each vertex the outgoing vectors are linearly independent. A velocity
may thus prescribe their scalar products independently. Assign each edge
to its lower vertex so its upper vertex contributes zero to the variation. -/

namespace LottTheorems.Simplex.RealChart
noncomputable section
open Finset
variable {K d : ℕ}

/-- An arbitrary family of scalar products can be realized simultaneously. -/
theorem realizes {ι : Type} {v : ι → Fin d → ℝ} (h : LinearIndependent ℝ v)
    (b : ι → ℝ) : ∃ x : Fin d → ℝ, ∀ i, ∑ j, v i j * x j = b i := by
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℝ v).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp h)
  let f := (Finsupp.linearCombination ℝ b).comp g
  have hf (i : ι) : f (v i) = b i := by
    have hi := DFunLike.congr_fun hg (Finsupp.single i 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at hi
    simp [f,hi]
  refine ⟨fun j => f (Pi.single j 1), fun i => ?_⟩
  have he : ∑ j, v i j • (Pi.single j 1 : Fin d → ℝ) = v i := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  have ha := congrArg f he
  rw [map_sum,hf] at ha
  simpa only [map_smul,smul_eq_mul] using ha

def diff (e : SimplexEdge K) (j : Fin d) : RealVertices K d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj e.1.1 : RealVertices K d →L[ℝ] Fin d → ℝ) -
      ContinuousLinearMap.proj e.1.2)

def derivative (x : RealVertices K d) : RealVertices K d →L[ℝ] SimplexEdge K → ℝ :=
  ContinuousLinearMap.pi fun e => ∑ j : Fin d, (2 * diff e j x) • diff e j

theorem strictDerivative (x : RealVertices K d) :
    HasStrictFDerivAt realDistances (derivative x) x := by
  unfold realDistances derivative
  apply hasStrictFDerivAt_pi.mpr
  intro e
  apply HasStrictFDerivAt.fun_sum
  intro j _
  simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using!
    ((diff e j).hasStrictFDerivAt (x := x)).pow 2

theorem derivative_apply (x y : RealVertices K d) (e : SimplexEdge K) :
    derivative x y e = ∑ j, 2 * (x e.1.1 j - x e.1.2 j) * (y e.1.1 j - y e.1.2 j) := by
  simp [derivative,diff]

def center (Δ : Fin K → Point d) (r : ℝ) : RealVertices K d :=
  fun i j => 1/2 + r * (Δ i j : ℝ)

theorem distances_center (Δ : Fin K → Point d) (r : ℝ) :
    realDistances (center Δ r) = realTarget Δ (r^2) := by
  funext e
  simp only [realDistances,center,realTarget,edgeDistance,sqDist,Int.cast_sum,Int.cast_pow,
    Int.cast_sub,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem fullRank {Δ : Fin K → Point d} (hne : Nondegenerate Δ) {r : ℝ} (hr : 0 < r) :
    Function.Surjective (derivative (center Δ r)) := by
  intro b
  let u : RealVertices K d := fun i j => Δ i j
  let t (i j : Fin K) : ℝ := if hij : i < j then -(b ⟨(i,j),hij⟩) / (2*r) else 0
  have hv (i : Fin K) : ∃ x : Fin d → ℝ, ∀ j : Fin K, j ≠ i →
      ∑ p, (u j p - u i p) * x p = t i j := by
    have hl := (affineIndependent_iff_linearIndependent_vsub ℝ u i).mp hne
    obtain ⟨x,hx⟩ := realizes hl (fun j => t i j.val)
    exact ⟨x,fun j hj => hx ⟨j,hj⟩⟩
  choose y hy using hv
  refine ⟨y,?_⟩
  funext e
  rcases e with ⟨⟨i,j⟩,hij⟩
  change i < j at hij
  rw [derivative_apply]
  calc
    _ = -(2*r) * ((∑ p, (u j p - u i p) * y i p) +
        ∑ p, (u i p - u j p) * y j p) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p _
      simp only [center,u]
      ring
    _ = _ := by
      rw [hy i j hij.ne', hy j i hij.ne]
      simp only [t, dif_pos hij, dif_neg hij.not_gt, add_zero]
      field_simp

end
end LottTheorems.Simplex.RealChart
