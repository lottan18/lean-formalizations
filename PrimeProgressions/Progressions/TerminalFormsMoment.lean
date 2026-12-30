import Progressions.TerminalFormsEval

/-! Expand the terminal moments, with one independent inner sample for
each copy and a single common sample of the PET and corner variables. -/
open Finset Polynomial PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Progressions.Dual GCS Reference
variable {ι : Type} {d s j n H B M N : ℕ} {u t : Finset ι} {r : ι} {p : ι → Y d}


lemma pow_average (j : ℕ) (f : Fin M → ℝ) :
    average f ^ j = average fun y : Fin j → Fin M => ∏ b, f (y b) := by
  have h : (∏ _b : Fin j, average f) = average fun y : Fin j → Fin M => ∏ b, f (y b) := by
    simp only [average,prod_div_distrib,Fintype.card_fun,Nat.cast_pow]
    rw [Fintype.prod_sum (fun (_ : Fin j) (x : Fin M) => f x),prod_const,card_univ]
  simpa using h

variable (p : ι → Y d) (e : Labels u r s) (ρ : Box d N → ℝ)

lemma active_product (hu : TerminalData u t p r)
    (h : Params n H) (z : T s B) (y : Fin j → Fin M) (b : Fin j)
    (γ : Fin s) (x : Box d N) :
    (∏ v : ↥(corners (univ.erase γ)),
      ρ (x + evalVec N h z y (list n p e (.inr (b,.inr ⟨γ,v⟩) : Index u t s j)))) =
    block (univ.erase γ)
      (activeAt (variableBox N H n (slopes p e)) (offsets N H n p e) (fun _ => ρ) B M γ)
        (z,(h,x),y b) := by
  simp_rw [eval_face p e hu h z y b γ _ x]
  unfold block activeAt
  rw [← prod_coe_sort (corners (univ.erase γ))]

lemma inner_product (hu : TerminalData u t p r)
    (h : Params n H) (z : T s B) (y : Fin j → Fin M) (b : Fin j) (x : Box d N) :
    (∏ a : Inner u t s, ρ (x + evalVec N h z y (list n p e (.inr (b,a))))) =
    weighted (restAt (variableBox N H n (slopes p e)) (inactive u t p r ρ) B M)
      (activeAt (variableBox N H n (slopes p e)) (offsets N H n p e) (fun _ => ρ) B M)
      (z,(h,x),y b) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_sigma,weighted]
  congr 1
  · have hz : corners (univ : Finset (Fin s)) = univ := by ext; simp
    rw [block,hz]
    refine prod_congr rfl fun v _ => ?_
    simp_rw [eval_inactive p e h z y b v,← add_assoc]
    unfold restAt inactive
    rw [← prod_coe_sort (t \ u)]
  exact prod_congr rfl fun γ _ => active_product p e ρ hu h z y b γ x

lemma index_product (hu : TerminalData u t p r)
    (h : Params n H) (z : T s B) (y : Fin j → Fin M) (x : Box d N) :
    (∏ a : Index u t s j, ρ (x + evalVec N h z y (list n p e a))) =
    block univ (rootAt (variableBox N H n (slopes p e)) ρ B) (z,h,x) *
    ∏ b, weighted (restAt (variableBox N H n (slopes p e)) (inactive u t p r ρ) B M)
      (activeAt (variableBox N H n (slopes p e)) (offsets N H n p e) (fun _ => ρ) B M)
      (z,(h,x),y b) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  congr 1
  · have hz : corners (univ : Finset (Fin s)) = univ := by ext; simp
    rw [block,hz]
    simp_rw [eval_root p e h z y]
    rfl
  exact prod_congr rfl fun b _ => inner_product p e ρ hu h z y b x

variable [NeZero N]

def rectAverage (B M H : ℕ) {α : Type} [Fintype α] (q : α → Fin d → Full n s j)
    (ρ : Box d N → ℝ) :=
  average fun z : T s B => average fun h : Params n H =>
    average fun y : Fin j → Fin M => average fun x : Box d N =>
      ∏ a, ρ (x + evalVec N h z y (q a))

/-- Exact identification of the terminal moments of the PET estimate
with polynomial averages over rectangular ranges. -/
theorem moment_eq (hu : TerminalData u t p r) (n H B M j : ℕ) :
    Mj (variableBox N H n (slopes p e)) (offsets N H n p e) (inactive u t p r ρ) ρ B M j =
      rectAverage B M H (list (t:=t) (j:=j) n p e) ρ := by
  unfold Mj moment rectAverage
  rw [av_prod]
  refine congrArg average (funext fun z => ?_)
  rw [av_prod]
  refine congrArg average (funext fun h => ?_)
  conv_rhs => rw [average_comm]
  refine congrArg average (funext fun x => ?_)
  rw [remaining,pow_average,← average_const_mul]
  exact congrArg average (funext fun y => (index_product p e ρ hu h z y x).symm)

end Progressions.Terminal.Forms
