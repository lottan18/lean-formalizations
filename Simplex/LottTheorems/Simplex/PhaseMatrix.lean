import LottTheorems.Simplex.PhaseSplit
/-! The crossing phase as a rectangular matrix with one coefficient per edge. -/
namespace LottTheorems.Simplex
open Finset
noncomputable section

def upperEdge {K : ℕ} (θ : SimplexEdge K → ℝ) (i j : Fin K) : ℝ :=
  if h : i < j then θ ⟨(i,j),h⟩ else 0

/-- Unordered edge coefficients extended symmetrically off the diagonal. -/
def edgeMatrix {K : ℕ} (θ : SimplexEdge K → ℝ) (i j : Fin K) : ℝ := upperEdge θ i j + upperEdge θ j i

private theorem sum_supported {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (f : I → ℝ) (h : ∀ i, ¬p i → f i = 0) :
    (∑ i, f i) = ∑ i : {i // p i}, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  have hzero : ∑ i : {i // ¬p i}, f i.val = 0 :=
    sum_eq_zero fun i _ => h _ i.property
  rw [hzero, add_zero]

private theorem sum_upperEdge {K : ℕ} (θ : SimplexEdge K → ℝ) (w : Fin K → Fin K → ℝ) :
    (∑ e, θ e * w e.val.1 e.val.2) = ∑ i, ∑ j, upperEdge θ i j * w i j := by
  let f (ij : Fin K × Fin K) := upperEdge θ ij.1 ij.2 * w ij.1 ij.2
  have hh := sum_supported (fun ij : Fin K × Fin K => ij.1 < ij.2) f
    (fun ij hn => by simp [f,upperEdge,hn])
  rw [Fintype.sum_prod_type] at hh
  change _ = ∑ i, ∑ j, f (i,j)
  rw [hh]
  apply sum_congr rfl
  intro e _
  simp [f,upperEdge,e.property]

private theorem latticeDot_swap {d : ℕ} (x y : Point d) : latticeDot x y = latticeDot y x := by
  simp only [latticeDot,mul_comm]

theorem crossPhase_eq_matrix {K d : ℕ} (θ : SimplexEdge K → ℝ) (l r : Fin K → Point d) :
    crossPhase θ l r = -2 * ∑ i, ∑ j, edgeMatrix θ i j * (latticeDot (l i) (r j) : ℝ) := by
  unfold crossPhase
  apply congrArg ((-2:ℝ) * ·)
  simp only [Int.cast_add,mul_add,Finset.sum_add_distrib,edgeMatrix,add_mul]
  rw [sum_upperEdge θ (fun i j => (latticeDot (l i) (r j) : ℝ)),
    sum_upperEdge θ (fun i j => (latticeDot (r i) (l j) : ℝ))]
  congr 1
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by rw [latticeDot_swap (r i) (l j)]))

theorem crossPhase_cut_matrix {K d : ℕ} (p : Fin K → Prop) [DecidablePred p]
    (θ : SimplexEdge K → ℝ) (x : {i // p i} → Point d) (y : {i // ¬p i} → Point d) :
    crossPhase θ (cutExtension p x) (cutExtension (fun i => ¬p i) y) =
      -2 * ∑ i : {i // p i}, ∑ j : {i // ¬p i}, edgeMatrix θ i.val j.val * (latticeDot (x i) (y j):ℝ) := by
  rw [crossPhase_eq_matrix]
  congr 1
  rw [sum_supported p _ (by intro i hi; simp [cutExtension,hi,latticeDot])]
  apply sum_congr rfl
  intro i _
  rw [sum_supported (fun j => ¬p j) _ (by intro j hj; simp [cutExtension,hj,latticeDot])]
  apply sum_congr rfl
  intro j _
  simp only [cutExtension,dif_pos i.property,dif_pos j.property]

end
end LottTheorems.Simplex
