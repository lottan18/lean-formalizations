import LottTheorems.Simplex.PhaseSplit

/-! Applying the counting-measure cut reduction to the actual edge Fourier sum
on arbitrary finite vertex supports (in particular [N]^d at every vertex). -/
namespace LottTheorems.Simplex
open Finset UnitAddTorus CircleMethod
noncomputable section

private theorem cutL2_prod_dec {I : Type*} [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)] (F : ∀ i, Y i → ℂ) :
    cutL2 (fun x : ∀ i, Y i => ∏ i, F i (x i)) = ∏ i, cutL2 (F i) := by
  apply (sq_eq_sq₀ (cutL2_nonneg _) (prod_nonneg (fun i _ => cutL2_nonneg _))).mp
  simp only [cutL2_sq, norm_prod, ← Finset.prod_pow, Fintype.prod_sum]

set_option maxHeartbeats 400000 in
theorem configurationSum_cut_bound {K d : ℕ} (p : Fin K → Prop) [DecidablePred p]
    {X : Fin K → Type*} [∀ i, Fintype (X i)] (θ : SimplexEdge K → ℝ)
    (pos : ∀ i, X i → Point d) (F : ∀ i, X i → ℂ) :
    let L := fun (x : ∀ i : {i // p i}, X i.val) => cutExtension p (fun i => pos i (x i))
    let R := fun (y : ∀ i : {i // ¬p i}, X i.val) => cutExtension (fun i => ¬p i) (fun i => pos i (y i))
    ‖∑ z : ∀ i, X i, mFourier (edgeDistance (fun i => pos i (z i))) (fun e => (θ e : UnitAddCircle)) *
      ∏ i, F i (z i)‖ ≤ cutOpNorm (fun x y => stdExp (crossPhase θ (L x) (R y))) * ∏ i, cutL2 (F i) := by
  classical
  dsimp only
  let L := fun (x : ∀ i : {i // p i}, X i.val) => cutExtension p (fun i => pos i (x i))
  let R := fun (y : ∀ i : {i // ¬p i}, X i.val) => cutExtension (fun i => ¬p i) (fun i => pos i (y i))
  let M := fun x y => stdExp (crossPhase θ (L x) (R y))
  let u := fun x => stdExp (simplexPhase θ (L x))
  let v := fun y => stdExp (simplexPhase θ (R y))
  let E := Equiv.piEquivPiSubtypeProd p X
  have hcut := cut_reduction M u (fun x => ∏ i, F i.val (x i))
    v (fun y => ∏ i, F i.val (y i)) (fun _ => norm_stdExp _) (fun _ => norm_stdExp _)
  rw [cutL2_prod_dec (fun (i : {i // p i}) => F i.val),
      cutL2_prod_dec (fun (i : {i // ¬p i}) => F i.val)] at hcut
  have hsum : (∑ z : ∀ i, X i, mFourier (edgeDistance (fun i => pos i (z i))) (fun e => (θ e : UnitAddCircle)) *
        ∏ i, F i (z i)) =
      ∑ x, (u x * ∏ i, F i.val (x i)) * ∑ y, M x y * (v y * ∏ j, F j.val (y j)) := by
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    have hz : (fun i => pos i (E.symm (x,y) i)) = L x + R y := by
      funext i
      by_cases hi : p i <;> simp [E,L,R,cutExtension,Equiv.piEquivPiSubtypeProd,hi]
    rw [mFourier_simplexPhase,hz,show stdExp (simplexPhase θ (L x+R y)) = u x*M x y*v y from
      simplexPhase_on_cut p θ (fun i => pos i (x i)) (fun i => pos i (y i))]
    rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => F i (E.symm (x,y) i))]
    have hl (i : {i // p i}) : E.symm (x,y) i.val = x i := by
      simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos i.property]
    have hr (i : {i // ¬p i}) : E.symm (x,y) i.val = y i := by
      simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg i.property]
    simp only [hl,hr]
    ring
  rw [hsum,← Fintype.prod_subtype_mul_prod_subtype p (fun i => cutL2 (F i)), ← mul_assoc]
  exact hcut

end
end LottTheorems.Simplex
