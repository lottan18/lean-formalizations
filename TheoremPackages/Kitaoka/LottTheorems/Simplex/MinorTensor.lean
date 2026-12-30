import LottTheorems.Simplex.MinorBox
import LottTheorems.Simplex.MinorCoordinates
import LottTheorems.Simplex.ConfigurationCut

/-! Bilinear forms on boxes and their coordinatewise tensor products, §6. -/
namespace LottTheorems.Simplex
open Finset CircleMethod
open scoped Classical
noncomputable section

def minorLeft {K : ℕ} (C : BalancedCut K) : Fin (K/2) ≃ {i // i ∈ cutSide C} :=
  (Finset.equivFinOfCardEq (cutSide_card C)).symm

def minorRight {K : ℕ} (C : BalancedCut K) :
    Fin (K-K/2) ≃ {i // i ∉ cutSide C} :=
  (Finset.equivFinOfCardEq (s := (cutSide C)ᶜ)
    (by simp [Finset.card_compl, cutSide_card] : ((cutSide C)ᶜ).card = K-K/2)).symm.trans
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))

theorem minorRect_entry {K : ℕ} (C : BalancedCut K) (θ : SimplexEdge K → ℝ)
    (i : Fin (K/2)) (j : Fin (K-K/2)) :
    minorRect C θ (i,j) = -2 * edgeMatrix θ (minorLeft C i).val (minorRight C j).val := by
  let a := (minorLeft C i).val
  let b := (minorRight C j).val
  let e := (cutRectIndices C (i,j)).val
  have he : e.val = {a,b} := rfl
  have hn : a ≠ b := by
    intro h
    apply (minorRight C j).property
    change b ∈ cutSide C
    rw [← h]
    exact (minorLeft C i).property
  change -2 * θ ((orderedEdgeEquiv K).symm e) = -2 * edgeMatrix θ a b
  rcases lt_or_gt_of_ne hn with h | h
  · have hi : (orderedEdgeEquiv K).symm e = ⟨(a,b),h⟩ :=
      (orderedEdgeEquiv K).symm_apply_eq.mpr (Subtype.ext he)
    simp [edgeMatrix,upperEdge,hi,h,not_lt.mpr h.le]
  · have hi : (orderedEdgeEquiv K).symm e = ⟨(b,a),h⟩ :=
      (orderedEdgeEquiv K).symm_apply_eq.mpr (Subtype.ext (he.trans (Finset.pair_comm _ _)))
    simp [edgeMatrix,upperEdge,hi,h,not_lt.mpr h.le]

def minorBoxKernel {K : ℕ} (C : BalancedCut K) (N d : ℕ) (θ : SimplexEdge K → ℝ) :
    Matrix ({i // i ∈ cutSide C} → ↥(box d N)) ({i // i ∉ cutSide C} → ↥(box d N)) ℂ :=
  fun x y => stdExp (crossPhase θ
    (cutExtension (fun i => i ∈ cutSide C) (fun i => (x i).val))
    (cutExtension (fun i => i ∉ cutSide C) (fun i => (y i).val)))

private theorem stdExp_sum_minor {d : ℕ} (f : Fin d → ℝ) :
    stdExp (∑ k, f k) = ∏ k, stdExp (f k) := by
  simp only [stdExp_def, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

/-- Tensorization on the entire integer box, without enlarging any side. -/
theorem minorBoxKernel_tensor {K : ℕ} (C : BalancedCut K) (N d : ℕ)
    (θ : SimplexEdge K → ℝ) :
    cutOpNorm (minorBoxKernel C N d θ) =
      cutOpNorm (torusCutKernel N (fun e => (minorRect C θ e : UnitAddCircle))) ^ d := by
  let e := minorTensorChart N d (minorLeft C)
  let f := minorTensorChart N d (minorRight C)
  let T := torusCutKernel N (fun e => (minorRect C θ e : UnitAddCircle))
  have heq : (fun x y => minorBoxKernel C N d θ (e x) (f y) : Matrix _ _ ℂ) = cutPower d T := by
    funext x y
    unfold minorBoxKernel cutPower T
    simp_rw [torusCutKernel_real]
    rw [← stdExp_sum_minor,crossPhase_cut_matrix]
    apply congrArg stdExp
    have hr : (∑ i : {i // i ∈ cutSide C}, ∑ j : {i // i ∉ cutSide C},
        edgeMatrix θ i.val j.val * (latticeDot (e x i).val (f y j).val : ℝ)) =
        ∑ i, ∑ j, edgeMatrix θ (minorLeft C i).val (minorRight C j).val *
          (latticeDot (e x (minorLeft C i)).val (f y (minorRight C j)).val : ℝ) := by
      symm
      exact Fintype.sum_equiv (minorLeft C) _ _ (fun i =>
        Fintype.sum_equiv (minorRight C) _ _ (fun j => rfl))
    rw [show @Finset.univ _ (Subtype.fintype (fun i => i ∈ cutSide C)) =
          (Finset.univ : Finset ↥(cutSide C)) by
        exact congrArg (fun t : Fintype ↥(cutSide C) => @Finset.univ _ t)
          (Subsingleton.elim _ _)]
    apply Eq.trans (congrArg ((-2:ℝ)*·) hr)
    simp only [e,f,latticeDot, Int.cast_sum, Int.cast_mul, minorTensorChart_entry,
      Int.cast_add, Int.cast_one, Int.cast_natCast, Finset.mul_sum, Fintype.sum_prod_type,
      minorRect_entry]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [← cutOpNorm_reindex e f (minorBoxKernel C N d θ), heq, cutOpNorm_power]

end
end LottTheorems.Simplex
