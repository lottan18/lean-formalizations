import Progressions.WeightedFaces
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open GCS
variable {I J Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Z]

variable [Nonempty J] [Nonempty Z]
variable (F : Form I J Z) (g ν : I → Form I J Z)

theorem iterate (hg : Missing g) (hν : Missing ν)
    (h : ∀ j z x, |g j z x| ≤ ν j z x) (S : Finset I) :
    |average (integrand F g ν ∅)| ^ (2 ^ S.card) ≤
      |average (integrand F g ν S)| * ∏ j ∈ S, average (block (S.erase j) (ν j)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hb,ha⟩ := step F g ν S i hi hg hν h
    rw [card_insert_of_notMem hi,pow_succ,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) ih 2).trans
    rw [mul_pow,sq_abs,abs_of_nonneg hb,prod_insert hi,erase_insert hi,
      ← mul_assoc,mul_comm (average (integrand F g ν (insert i S))),← prod_pow]
    apply mul_le_mul ha _ (prod_nonneg fun _ _ => sq_nonneg _) ((sq_nonneg _).trans ha)
    apply prod_le_prod (fun _ _ => sq_nonneg _)
    intro j hj
    have hij : i ≠ j := by rintro rfl;exact hi hj
    rw [erase_insert_of_ne hij]
    exact mono_block _ _ (fun hm => hi (mem_erase.mp hm).2) _

def count (F : Form I J Z) (g : I → Form I J Z) :=
  average fun z => average fun x => F z x * ∏ i, g i z x

def weighted (F : Form I J Z) (ν : I → Form I J Z) (p : Env I J Z) :=
  block univ F p * ∏ j, block (univ.erase j) (ν j) p

def pairSamples (I J : Type*) : (I → J) × (I → J) ≃ Samples I J where
  toFun p i b := if b then p.2 i else p.1 i
  invFun t := (fun i => t i false,fun i => t i true)
  left_inv _ := rfl
  right_inv t := by funext i b;cases b <;> rfl

theorem empty_eq : average (integrand F g ν ∅) = count F g := by
  have hc : corners (∅ : Finset I) = {fun _ => false} := by
    ext v
    simp [funext_iff]
  rw [av_prod,average_comm]
  unfold count
  congr 1
  funext z
  rw [← average_equiv (pairSamples I J),av_prod]
  have hval (x y : I → J) : GCS.val (pairSamples I J (x,y)) (fun _ => false) = x := rfl
  simp [integrand,atFace,faceFn,block,hc,hval,average_const]

theorem final_eq : integrand F g ν univ = weighted F ν := by
  funext p
  simp [integrand,weighted,atFace,faceFn]

/-- The weighted von Neumann inequality (3.27)–(3.28). Apply
Cauchy–Schwarz jointly in the common parameters and the unfrozen
coordinates. This absorbs the final Hölder step into the iteration. -/
theorem weighted_von_neumann [Nonempty I] (hg : Missing g) (hν : Missing ν)
    (h : ∀ j z x, |g j z x| ≤ ν j z x) :
    0 ≤ average (weighted F ν) ∧
    |count F g| ^ (2 ^ Fintype.card I) ≤
      average (weighted F ν) * ∏ j, average (block (univ.erase j) (ν j)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hp := (step F g ν (univ.erase i) i (notMem_erase i univ) hg hν h).1
  rw [insert_erase (mem_univ i),final_eq] at hp
  have hh := iterate F g ν hg hν h univ
  rw [card_univ,final_eq,empty_eq,abs_of_nonneg hp] at hh
  exact ⟨hp,hh⟩

end Progressions.Terminal
