import LottTheorems.Simplex.MinorFourier
import LottTheorems.Simplex.CutHybrid
import LottTheorems.Simplex.ScaleCoverage

/-! Rational phases and the complete residue matrix in §8. -/
namespace LottTheorems.Simplex
open Finset CircleMethod
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def majorFraction {K q : ℕ} (a : SimplexEdge K → ZMod q) (e : SimplexEdge K) : ℝ :=
  ((a e).val : ℝ) / q

def majorRep {d q : ℕ} (x : Fin d → ZMod q) : Point d := fun j => (x j).val

theorem major_mod_phase {K d q : ℕ} [NeZero q] (a : SimplexEdge K → ZMod q)
    (x : Fin K → Point d) :
    stdExp (simplexPhase (majorFraction a) x) =
      ZMod.stdAddChar (∑ e, a e * (edgeDistance x e : ZMod q)) := by
  have he : simplexPhase (majorFraction a) x =
      ((∑ e, ((a e).val:ℤ) * edgeDistance x e : ℤ) : ℝ) / q := by
    simp only [simplexPhase, majorFraction, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      div_mul_eq_mul_div, Finset.sum_div]
  rw [he, stdExp_div_eq_stdAddChar]
  simp

/-- Rational phases only see the residues, including for negative source coordinates. -/
theorem major_mod_phase_residue {K d q : ℕ} [NeZero q] (a : SimplexEdge K → ZMod q)
    (x : Fin K → Point d) :
    stdExp (simplexPhase (majorFraction a) (fun i => majorRep (fun j => (x i j : ZMod q)))) =
      stdExp (simplexPhase (majorFraction a) x) := by
  rw [major_mod_phase,major_mod_phase]
  simp [edgeDistance,sqDist,majorRep]

def majorRight {K : ℕ} (C : BalancedCut K) :
    ↥((cutSide C)ᶜ) ≃ {i // i ∉ cutSide C} :=
  Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)

def majorCoeff {K q : ℕ} (C : BalancedCut K) (a : SimplexEdge K → ZMod q)
    (i : cutSide C) (j : ↥((cutSide C)ᶜ)) : ZMod q :=
  a ((orderedEdgeEquiv K).symm (cutMatrixEdge C i j).val)

def majorMatrix {K q : ℕ} (C : BalancedCut K) (a : SimplexEdge K → ZMod q) :=
  doubledCutMatrix C (fun e => a ((orderedEdgeEquiv K).symm e.val))

theorem major_edge_matrix {K q : ℕ} (C : BalancedCut K) (a : SimplexEdge K → ZMod q)
    (i : cutSide C) (j : ↥((cutSide C)ᶜ)) :
    edgeMatrix (majorFraction a) i.val j.val = ((majorCoeff C a i j).val : ℝ) / q := by
  have hn : i.val ≠ j.val := fun h => (Finset.mem_compl.mp j.property) (h ▸ i.property)
  rcases lt_or_gt_of_ne hn with h|h
  · have hi : (orderedEdgeEquiv K).symm (cutMatrixEdge C i j).val = ⟨(i.val,j.val),h⟩ :=
      (orderedEdgeEquiv K).symm_apply_eq.mpr (Subtype.ext rfl)
    simp [edgeMatrix, upperEdge, majorFraction, majorCoeff, hi, h, not_lt.mpr h.le]
  · have hi : (orderedEdgeEquiv K).symm (cutMatrixEdge C i j).val = ⟨(j.val,i.val),h⟩ :=
      (orderedEdgeEquiv K).symm_apply_eq.mpr (Subtype.ext (Finset.pair_comm _ _))
    simp [edgeMatrix, upperEdge, majorFraction, majorCoeff, hi, h, not_lt.mpr h.le]

/-- The residue cross-term has the negative of the doubled matrix, under
the complete Fourier-transform indexing of Lemma 8.2. -/
theorem major_cross_phase {K q d : ℕ} [NeZero q] (C : BalancedCut K)
    (a : SimplexEdge K → ZMod q) (x : Fin d × ↥(cutSide C) → ZMod q)
    (y : Fin d → ↥((cutSide C)ᶜ) → ZMod q) :
    stdExp (crossPhase (majorFraction a)
      (cutExtension (fun i => i ∈ cutSide C) (fun i => majorRep (fun k => x (k,i))))
      (cutExtension (fun i => i ∉ cutSide C) (fun j => majorRep
        (fun k => y k ((majorRight C).symm j))))) =
      dotChar (completeCutCoordMap (Fin d) (-(majorMatrix C a)) y) x := by
  let l (i : cutSide C) := majorRep (fun k => x (k,i))
  let r (j : {i // i ∉ cutSide C}) := majorRep (fun k => y k ((majorRight C).symm j))
  let w (i : cutSide C) (j : ↥((cutSide C)ᶜ)) :=
    ((majorCoeff C a i j).val:ℤ) * latticeDot (l i) (r (majorRight C j))
  have he : crossPhase (majorFraction a) (cutExtension (fun i => i ∈ cutSide C) l)
      (cutExtension (fun i => i ∉ cutSide C) r) =
      ((-2 * ∑ i, ∑ j, w i j : ℤ) : ℝ) / q := by
    rw [crossPhase_cut_matrix,
      show Subtype.fintype (fun i => i ∈ cutSide C) = Finset.Subtype.fintype (cutSide C)
        by exact Subsingleton.elim _ _]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_sum, mul_div_assoc, Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro i _
    apply Fintype.sum_equiv (majorRight C).symm
    intro j
    obtain ⟨k,rfl⟩ := (majorRight C).surjective j
    rw [Equiv.symm_apply_apply]
    change edgeMatrix (majorFraction a) i.val k.val * _ = _
    rw [major_edge_matrix]
    simp only [w,Int.cast_mul,Int.cast_natCast,div_mul_eq_mul_div]
  change stdExp (crossPhase (majorFraction a) (cutExtension (fun i => i ∈ cutSide C) l)
    (cutExtension (fun i => i ∉ cutSide C) r)) = _
  rw [he,stdExp_div_eq_stdAddChar,dotChar]
  apply congrArg ZMod.stdAddChar
  simp only [w,l,r,latticeDot,majorRep,Equiv.symm_apply_apply,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat,Int.cast_sum,Int.cast_natCast,ZMod.natCast_zmod_val,
    Finset.mul_sum,Fintype.sum_prod_type,completeCutCoordMap, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Matrix.mulVec,dotProduct,Finset.sum_mul, Matrix.neg_apply,
    majorMatrix,doubledCutMatrix,majorCoeff]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

end
end LottTheorems.Simplex
