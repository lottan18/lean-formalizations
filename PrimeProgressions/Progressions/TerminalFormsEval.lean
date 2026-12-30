import Progressions.TerminalFormsIndex
import Progressions.PETTerminal

/-! Evaluation on the exact finite sample sets used by the terminal
averages. The offset and the shifted y are computed in the integers
before reduction modulo N. -/
open Finset Polynomial PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Progressions.Dual GCS Reference
variable {ι : Type} {d s j n H B M N : ℕ} {u t : Finset ι} {r : ι} {p : ι → Y d}

def draw (h : Params n H) (z : T s B) (y : Fin j → Fin M) :
    AllVars n s j → ℤ :=
  Sum.elim (fun i => (h i).val + (1:ℤ)) (Sum.elim (fun b => (y b).val + (1:ℤ))
    (fun γ => (z γ.1 γ.2).val + (1:ℤ)))

theorem prior_draw (h : Params n H) (z : T s B) (y : Fin j → Fin M) :
    (MvPolynomial.eval (draw h z y)).comp (prior n s j) = MvPolynomial.eval (sample h) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [prior]
  · intro l; by_cases hl : l < n <;> simp [prior,draw,sample,hl]

theorem eval_full (p : ι → Y d) (r : ι) (a : Fin s → ι) (v : Slot ι s j)
    (i : Fin d) (h : Params n H) (z : T s B) (y : Fin j → Fin M) :
    MvPolynomial.eval (draw h z y) (full n p r a v i) =
      expr p r a v i (MvPolynomial.eval (sample h)) (fun b => (y b).val + (1:ℤ))
        (fun γ w => (z γ w).val + (1:ℤ)) := by
  rw [full,map_expr,prior_draw]
  simp only [Function.comp_def,MvPolynomial.eval_X,draw,Sum.elim_inr,Sum.elim_inl]

def evalVec (N : ℕ) (h : Params n H) (z : T s B) (y : Fin j → Fin M)
    (q : Fin d → Full n s j) : Box d N :=
  fun i => (MvPolynomial.eval (draw h z y) (q i) : ZMod N)

def timeAt (z : T s B) (y : Fin j → Fin M) (v : Slot ι s j) :=
  loc v.copy (fun b => (y b).val + (1:ℤ)) - lengthSum (val z v.bits)

theorem eval_full_vec (p : ι → Y d) (e : Labels u r s) (v : Slot ι s j)
    (h : Params n H) (z : T s B) (y : Fin j → Fin M) :
    evalVec N h z y (full n p r (active e) v) =
      offset (variableBox N H n (slopes p e) h) (val z v.bits) +
      pos N (p v.node - p r) h (timeAt z y v) := by
  have hlen : (∑ γ, ((z γ (v.bits γ)).val + (1:ℤ))) =
      (lengthSum (val z v.bits) : ℤ) := by
    simp [lengthSum,GCS.val]
  funext i
  rw [evalVec,eval_full,expr,hlen,Int.cast_add,Pi.add_apply]
  congr 1
  · simp only [offset,Finset.sum_apply,nsmul_eq_mul,Int.cast_sum,
      Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  · simp only [pos,evalY,← eval_map_apply,MvPolynomial.eval_C,timeAt,
      eval₂_eq_eval_map,projected]

variable (p : ι → Y d) (e : Labels u r s)

theorem eval_root (h : Params n H) (z : T s B) (y : Fin j → Fin M) (v : V s) :
    evalVec N h z y (list n p e (.inl v : Index u t s j)) =
      offset (variableBox N H n (slopes p e) h) (val z v) := by
  unfold Forms.list
  rw [eval_full_vec]
  simp only [slot]
  rw [pos_sub,sub_self,add_zero]

theorem eval_inactive (h : Params n H) (z : T s B) (y : Fin j → Fin M)
    (b : Fin j) (v : V s) (x : ↥(t \ u)) :
    evalVec N h z y (list n p e (.inr (b,.inl (v,x)))) =
      offset (variableBox N H n (slopes p e) h) (val z v) +
      pos N (p x.val - p r) h (yAt (y b) (val z v)) := by
  unfold Forms.list
  rw [eval_full_vec]
  rfl

theorem eval_face (hu : TerminalData u t p r)
    (h : Params n H) (z : T s B) (y : Fin j → Fin M) (b : Fin j) (γ : Fin s)
    (v : ↥(corners (univ.erase γ))) (x : Box d N) :
    x + evalVec N h z y (list n p e (.inr (b,.inr ⟨γ,v⟩) : Index u t s j)) =
      position (variableBox N H n (slopes p e)) (offsets N H n p e) B M γ
        ((h,x),y b) (val z v.val) := by
  unfold Forms.list
  rw [eval_full_vec]
  simp only [slot,active,pos_slope (e:=e) hu.linear,position,add_assoc]
  rfl

end Progressions.Terminal.Forms
