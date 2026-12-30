import LottTheorems.Simplex.MinorTensor
import LottTheorems.Simplex.MinorMoment
import LottTheorems.Simplex.MinorCover

/-! §7.1. From the d-dimensional configuration sum to the product of
normalized scalar cut kernels on the full edge torus. -/

namespace LottTheorems.Simplex
noncomputable section
open Finset
open scoped Classical

def minorInputScale {K d : ℕ} (N : ℕ) (F : Fin K → Point d → ℝ) : ℝ :=
  (N:ℝ)^((K:ℝ)*d/2) * ∏ i, Real.sqrt (∑ x ∈ box d N, F i x ^ 2)

theorem minorInputScale_nonneg {K d : ℕ} (N : ℕ) (F : Fin K → Point d → ℝ) :
    0 ≤ minorInputScale N F :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem minorBoxKernel_normalization {K : ℕ} (C : BalancedCut K) (N d : ℕ) [NeZero N]
    (β : UnitAddTorus (SimplexEdge K)) :
    cutOpNorm (minorBoxKernel C N d (fun e => edgeRepresentative (β e))) =
      (N:ℝ)^((K:ℝ)*d/2) * (minorNorm N β C)^d := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have he : (Real.sqrt ((N:ℝ)^K))^d = (N:ℝ)^((K:ℝ)*d/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp.le, ← Real.rpow_mul_natCast hp.le]
    congr 1
    ring
  rw [minorBoxKernel_tensor, minorNorm_real, normalizedTorusCutNorm,
    show K/2+(K-K/2) = K by omega, ← he, ← mul_pow, mul_div_cancel₀ _ (by positivity)]

theorem minor_configuration_cut {K d N : ℕ} [NeZero N] (F : Fin K → Point d → ℝ)
    (β : UnitAddTorus (SimplexEdge K)) (C : BalancedCut K) :
    ‖configurationFourierSum N F β‖ ≤ minorInputScale N F * (minorNorm N β C)^d := by
  let θ := fun e => edgeRepresentative (β e)
  let p := fun i => i ∈ cutSide C
  have h := configurationSum_cut_bound (X := fun _ => ↥(box d N)) p θ
    (fun _ x => x.val) (fun i x => (F i x.val:ℂ))
  have hb : (fun e => (θ e : UnitAddCircle)) = β := by
    funext e
    simp only [θ, edgeRepresentative, AddCircle.coe_equivIco]
  rw [configurationFourierSum_eq_sum_box]
  rw [hb] at h
  refine h.trans_eq ?_
  rw [show Subtype.fintype p = Finset.Subtype.fintype (cutSide C) by exact Subsingleton.elim _ _]
  change cutOpNorm (minorBoxKernel C N d θ) *
    (∏ i, cutL2 (fun z : ↥(box d N) => (F i z.val:ℂ))) = _
  simp_rw [minor_box_l2]
  unfold θ
  rw [minorBoxKernel_normalization, minorInputScale]
  ring

/-- The full pointwise bound, with exact cut weight and no losses in N. -/
theorem minor_configuration_product {K d N : ℕ} [NeZero N] (hK : 2 ≤ K)
    (F : Fin K → Point d → ℝ) (β : UnitAddTorus (SimplexEdge K)) :
    ‖configurationFourierSum N F β‖ ≤
      minorInputScale N F * minorProduct N (2*balancedCutTau K d) β :=
  minor_geometric_average hK (minorNorm N β) (fun C => analyticCutNorm_nonneg N C _)
    (minorInputScale_nonneg N F) (minor_configuration_cut F β)

end
end LottTheorems.Simplex
