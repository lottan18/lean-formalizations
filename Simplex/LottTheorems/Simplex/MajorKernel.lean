import LottTheorems.Simplex.MajorKernelPhase

/-! The product of the real and rational phases on each side of a cut. -/
namespace LottTheorems.Simplex
open Finset UnitAddTorus CircleMethod
open scoped Classical
noncomputable section

private theorem major_cutL2_prod {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Type*} [Fintype Y] (F : I → Y → ℂ) :
    cutL2 (fun x : I → Y => ∏ i, F i (x i)) = ∏ i, cutL2 (F i) := by
  apply (sq_eq_sq₀ (cutL2_nonneg _) (prod_nonneg (fun i _ => cutL2_nonneg _))).mp
  simp only [cutL2_sq, norm_prod, ← Finset.prod_pow, Fintype.prod_sum]

set_option maxHeartbeats 900000 in
/-- The two quadratic phases use independent points extracted from one record.
Both give one-sided phases of unit modulus, as in the unlifted cut reduction. -/
theorem major_two_cut {K d : ℕ} (p : Fin K → Prop) [DecidablePred p]
    {X : Type*} [Fintype X] (θ b : SimplexEdge K → ℝ)
    (pos res : X → Point d) (F : Fin K → X → ℂ) :
    let L := fun (f : X → Point d) (x : {i // p i} → X) => cutExtension p (fun i => f (x i))
    let R := fun (f : X → Point d) (y : {i // ¬p i} → X) => cutExtension (fun i => ¬p i) (fun i => f (y i))
    ‖∑ z : Fin K → X, mFourier (edgeDistance (pos ∘ z)) (fun e => (θ e : UnitAddCircle)) *
        stdExp (simplexPhase b (res ∘ z)) * ∏ i, F i (z i)‖ ≤
      cutOpNorm (fun x y => stdExp (crossPhase θ (L pos x) (R pos y)) *
        stdExp (crossPhase b (L res x) (R res y))) * ∏ i, cutL2 (F i) := by
  dsimp only
  let L := fun (f : X → Point d) (x : {i // p i} → X) => cutExtension p (fun i => f (x i))
  let R := fun (f : X → Point d) (y : {i // ¬p i} → X) => cutExtension (fun i => ¬p i) (fun i => f (y i))
  let M := fun x y => stdExp (crossPhase θ (L pos x) (R pos y)) *
    stdExp (crossPhase b (L res x) (R res y))
  let u := fun x => stdExp (simplexPhase θ (L pos x)) * stdExp (simplexPhase b (L res x))
  let v := fun y => stdExp (simplexPhase θ (R pos y)) * stdExp (simplexPhase b (R res y))
  let E := Equiv.piEquivPiSubtypeProd p (fun _ => X)
  have hcut := cut_reduction M u (fun x => ∏ i, F i.val (x i))
    v (fun y => ∏ i, F i.val (y i)) (fun _ => by simp [u,norm_stdExp])
    (fun _ => by simp [v,norm_stdExp])
  rw [major_cutL2_prod (fun (i : {i // p i}) => F i.val),
      major_cutL2_prod (fun (i : {i // ¬p i}) => F i.val)] at hcut
  have hsum : (∑ z : Fin K → X, mFourier (edgeDistance (pos ∘ z)) (fun e => (θ e : UnitAddCircle)) *
        stdExp (simplexPhase b (res ∘ z)) * ∏ i, F i (z i)) =
      ∑ x, (u x * ∏ i, F i.val (x i)) * ∑ y, M x y * (v y * ∏ j, F j.val (y j)) := by
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    have hz (f : X → Point d) : f ∘ E.symm (x,y) = L f x + R f y := by
      funext i
      by_cases hi : p i <;> simp [E,L,R,cutExtension,Equiv.piEquivPiSubtypeProd,hi]
    have hphase (t : SimplexEdge K → ℝ) (f : X → Point d) :
        stdExp (simplexPhase t (f ∘ E.symm (x,y))) = stdExp (simplexPhase t (L f x)) *
          stdExp (crossPhase t (L f x) (R f y)) * stdExp (simplexPhase t (R f y)) := by
      rw [hz]
      exact simplexPhase_on_cut p t _ _
    rw [mFourier_simplexPhase, hphase, hphase b res]
    rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => F i (E.symm (x,y) i))]
    have hl (i : {i // p i}) : E.symm (x,y) i.val = x i := by
      simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos i.property]
    have hr (i : {i // ¬p i}) : E.symm (x,y) i.val = y i := by
      simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg i.property]
    simp only [hl,hr,u,M,v]
    ring
  rw [hsum,← Fintype.prod_subtype_mul_prod_subtype p (fun i => cutL2 (F i)), ← mul_assoc]
  exact hcut

/-- A vertex record for the lifted sum before expanding its convolution. -/
abbrev MajorRecord (d P q : ℕ) := ↥(box d P) × (Fin d → ZMod q)

def majorKernel {K q : ℕ} (C : BalancedCut K) (P d : ℕ) (a : SimplexEdge K → ZMod q)
    (θ : SimplexEdge K → ℝ) :
    Matrix ({i // i ∈ cutSide C} → MajorRecord d P q)
      ({i // i ∉ cutSide C} → MajorRecord d P q) ℂ := fun x y =>
  minorBoxKernel C P d θ (fun i => (x i).1) (fun j => (y j).1) *
    stdExp (crossPhase (majorFraction a)
      (cutExtension (fun i => i ∈ cutSide C) (fun i => majorRep (x i).2))
      (cutExtension (fun j => j ∉ cutSide C) (fun j => majorRep (y j).2)))

def majorRaw {K d P q : ℕ} [NeZero q] (a : SimplexEdge K → ZMod q)
    (β : UnitAddTorus (SimplexEdge K)) (F : Fin K → MajorRecord d P q → ℂ) : ℂ :=
  ∑ z : Fin K → MajorRecord d P q,
    mFourier (edgeDistance (fun i => (z i).1.val)) β *
    stdExp (simplexPhase (majorFraction a) (fun i => majorRep (z i).2)) *
    ∏ i, F i (z i)

theorem majorRaw_cut {K d P q : ℕ} [NeZero q] (C : BalancedCut K)
    (a : SimplexEdge K → ZMod q) (β : UnitAddTorus (SimplexEdge K))
    (F : Fin K → MajorRecord d P q → ℂ) :
    ‖majorRaw a β F‖ ≤ cutOpNorm (majorKernel C P d a (fun e => edgeRepresentative (β e))) *
      ∏ i, cutL2 (F i) := by
  let p := fun i => i ∈ cutSide C
  have h := major_two_cut p (fun e => edgeRepresentative (β e)) (majorFraction a)
    (fun x => x.1.val) (fun x => majorRep x.2) F
  dsimp only at h
  rw [show Subtype.fintype p = Finset.Subtype.fintype (cutSide C) by exact Subsingleton.elim _ _,
    show (fun e => (edgeRepresentative (β e) : UnitAddCircle)) = β by
      funext e; simp only [edgeRepresentative, AddCircle.coe_equivIco]] at h
  exact h

end
end LottTheorems.Simplex
