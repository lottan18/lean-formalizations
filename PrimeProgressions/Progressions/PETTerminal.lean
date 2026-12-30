import Progressions.PETStep
import Progressions.Terminal

/-!
# Identifying the terminal PET row

Recenter the terminal row at its distinguished function. Each other live
node contributes a multiaffine slope and a constant term. The product
over the remaining nodes is retained as the inactive product.
-/

noncomputable section
open Finset Polynomial PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
namespace Progressions.PET
open Reference GCS

variable {ι : Type} {d k n N H M B W : ℕ} {s t : Finset ι} {p : ι → Y d} {r : ι}

/-- A labelling of the remaining active nodes. -/
abbrev Labels (s : Finset ι) (r : ι) (k : ℕ) := Fin k ≃ ↥(s.erase r)

def slopes (p : ι → Y d) (e : Labels s r k) : Slopes k d :=
  fun j i => (projected p i r (e j).val).coeff 1

def offsets (N H n : ℕ) (p : ι → Y d) (e : Labels s r k) (u : Params n H) :
    Fin k → Box d N := fun j => pos N (p (e j).val - p r) u 0

def inactive (s t : Finset ι) (p : ι → Y d) (r : ι) (ρ : Box d N → ℝ)
    (u : Params n H) (y : ℤ) (x : Box d N) :=
  ∏ j ∈ t \ s, ρ (x + pos N (p j - p r) u y)

theorem pos_linear (q : Y d) (i : Fin d) (hq : (q i).natDegree ≤ 1)
    (u : Params n H) (y : ℤ) :
    pos N q u y i =
      (y : ZMod N) * ((MvPolynomial.eval (sample u) ((q i).coeff 1) : ℤ) : ZMod N)
        + pos N q u 0 i := by
  simp only [pos,evalY,eval_eq_sum_range' (show (q i).natDegree < 2 by omega),
    sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add,map_add,map_mul,
    MvPolynomial.eval_C,Int.cast_add,Int.cast_mul,mul_zero,add_zero]
  ring

theorem pos_slope {e : Labels s r k}
    (hl : ∀ j ∈ s, ∀ i, (projected p i r j).natDegree ≤ 1) (j : Fin k)
    (u : Params n H) (y : ℤ) :
    pos N (p (e j).val - p r) u y =
      y • variableBox N H n (slopes p e) u j + offsets N H n p e u j := by
  ext i
  rw [Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]
  exact pos_linear _ i (hl _ (mem_of_mem_erase (e j).property) _) u y

theorem slopes_produced {P : Family d M} (e : Labels s r k)
    (hh : History P W n p) (hl : ∀ j ∈ s, ∀ i, (projected p i r j).natDegree ≤ 1) :
    Produced P W n (slopes p e) :=
  fun j => .inr ⟨ι,p,(e j).val,r,hh,hl _ (mem_of_mem_erase (e j).property),rfl⟩

theorem slopes_ne (e : Labels s r k)
    (hn : ∀ j ∈ s, j ≠ r → ∀ i, (projected p i r j).coeff 1 ≠ 0) :
    ∀ j i, slopes p e j i ≠ 0 :=
  fun j => hn _ (mem_of_mem_erase (e j).property) (mem_erase.mp (e j).property).1

theorem prod_labels (e : Labels s r k) (F : ι → ℝ) :
    (∏ i ∈ s.erase r, F i) = ∏ j, F (e j).val := by
  rw [← prod_coe_sort]
  exact (Equiv.prod_comp e (fun i => F i.val)).symm

theorem terminal_prod (e : Labels s r k)
    (hl : ∀ j ∈ s, ∀ i, (projected p i r j).natDegree ≤ 1)
    (hr : r ∈ s) (hst : s ⊆ t)
    (ρ : Box d N → ℝ) (f : ι → Box d N → ℝ) (u : Params n H) (y : ℤ) (x : Box d N) :
    (∏ j ∈ t, factor s ρ f j (x + pos N (p j-p r) u y)) =
      f r x * inactive s t p r ρ u y x *
        ∏ j, f (e j).val (x + y • variableBox N H n (slopes p e) u j + offsets N H n p e u j) := by
  rw [← prod_sdiff hst,← mul_prod_erase s _ hr,prod_labels e]
  have hz : pos N (p r-p r) u y = 0 := by rw [pos_sub,sub_self]
  rw [hz,add_zero,← mul_assoc,mul_comm _ (factor s ρ f r x)]
  congr 1
  · congr 1
    · simp [factor,hr]
    · refine prod_congr rfl fun j hj => ?_
      simp [factor,(mem_sdiff.mp hj).2]
  · refine prod_congr rfl fun j _ => ?_
    rw [pos_slope (e:=e) hl,← add_assoc]
    simp [factor,mem_of_mem_erase (e j).property]

variable [NeZero N]

theorem terminal_row (e : Labels s r k)
    (hl : ∀ j ∈ s, ∀ i, (projected p i r j).natDegree ≤ 1)
    (hr : r ∈ s) (hst : s ⊆ t) (ρ : Box d N → ℝ) (f : ι → Box d N → ℝ) :
    row n H s t p ρ f = Terminal.raw (variableBox N H n (slopes p e))
      (offsets N H n p e) (f r) (fun j => f (e j).val) (inactive s t p r ρ) := by
  funext y
  rw [row,Terminal.raw]
  congr 1
  funext u
  rw [← average_equiv (Equiv.addRight (-pos N (p r) u y))]
  congr 1
  funext x
  rw [← terminal_prod e hl hr hst]
  refine prod_congr rfl fun j _ => ?_
  rw [Equiv.coe_addRight,pos_sub,sub_eq_add_neg,add_assoc,add_comm (-pos N (p r) u y)]


def terminalFaces (B M H n : ℕ) (p : ι → Y d) (e : Labels s r k) (ρ : Box d N → ℝ) :=
  Terminal.faces (variableBox N H n (slopes p e)) (offsets N H n p e) ρ B M

def terminalError (B M H n : ℕ) (t : Finset ι) (p : ι → Y d) (e : Labels s r k)
    (ρ : Box d N → ℝ) :=
  Terminal.removed (variableBox N H n (slopes p e)) (offsets N H n p e)
    (inactive s t p r ρ) ρ B M

open Progressions.Dual

theorem terminal_estimate [NeZero M] [NeZero B] [NeZero H] [NeZero k] (e : Labels s r k)
    (hl : ∀ j ∈ s, ∀ i, (projected p i r j).natDegree ≤ 1)
    (hr : r ∈ s) (hst : s ⊆ t) {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ}
    (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |row n H s t p ρ f y| ≤ C) :
    (max (|Terminal.window M (row n H s t p ρ f)| - 2*(k*B:ℕ)*C/M) 0) ^ (2^k) ≤
      (|cubeForm (allShifts B (variableBox N H n (slopes p e))) (fun _ => f r)|
        + terminalError B M H n t p e ρ) * terminalFaces B M H n p e ρ := by
  rw [terminal_row e hl hr hst]
  simp_rw [terminal_row e hl hr hst] at hb
  exact Terminal.original_bound _ _ _ _ _ ρ (hf r hr)
    (fun j => hf _ (mem_of_mem_erase (e j).property))
    hC hb

end Progressions.PET

