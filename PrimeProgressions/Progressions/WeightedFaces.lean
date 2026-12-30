import Progressions.Doubling
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open GCS
variable {I J Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Z]

def Missing (g : I → Form I J Z) := ∀ i z x y,
  (∀ j, j ≠ i → x j = y j) → g i z x = g i z y

variable (F : Form I J Z) (g ν : I → Form I J Z)

def faceFn (S : Finset I) (j : I) := if j ∈ S then ν j else g j

def atFace (S : Finset I) (j : I) := block (S.erase j) (faceFn g ν S j)

def integrand (S : Finset I) (p : Env I J Z) :=
  block S F p * ∏ j, atFace g ν S j p

def other (S : Finset I) (i : I) (p : RestEnv i J Z) (y : J) :=
  branch S i F p y *
    ∏ j ∈ univ.erase i, branch (S.erase j) i (faceFn g ν S j) p y

variable [Nonempty J]

def front (S : Finset I) (i : I) (f : Form I J Z) (p : RestEnv i J Z) :=
  branch S i f p (Classical.choice (inferInstance : Nonempty J))

theorem front_eq (S : Finset I) (i : I) (hg : Missing g) (p : RestEnv i J Z) (y : J × J) :
    block S (g i) (splitEquiv i (p,y)) = front S i (g i) p := by
  apply prod_congr rfl
  intro v _
  apply hg
  intro j hj
  simp [GCS.val,plug,off_splice,splitEquiv,hj]

theorem cut (S : Finset I) (i : I) (hi : i ∉ S) (hg : Missing g)
    (p : RestEnv i J Z) (y : J × J) :
    integrand F g ν S (splitEquiv i (p,y)) = front S i (g i) p * other F g ν S i p y.1 := by
  rw [integrand,← mul_prod_erase _ _ (mem_univ i),mul_left_comm,other]
  congr 1
  · simp only [atFace,faceFn,hi,if_false,erase_eq_of_notMem hi,front_eq g S i hg]
  rw [before S i hi]
  congr 1
  exact prod_congr rfl fun j _ => before (S.erase j) i
    (fun h => hi (mem_erase.mp h).2) _ p y

theorem join (S : Finset I) (i : I) (hi : i ∉ S) (hν : Missing ν)
    (p : RestEnv i J Z) (y : J × J) :
    integrand F g ν (insert i S) (splitEquiv i (p,y)) =
      front S i (ν i) p * (other F g ν S i p y.1 * other F g ν S i p y.2) := by
  rw [integrand,← mul_prod_erase _ _ (mem_univ i),mul_left_comm,other,other,mul_mul_mul_comm
    (branch S i F p y.1)]
  congr 1
  · simp only [atFace,faceFn,mem_insert_self,if_true,erase_insert hi,front_eq ν S i hν]
  rw [after S i hi,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hji := (mem_erase.mp hj).1
  have hh : faceFn g ν (insert i S) j = faceFn g ν S j := by simp [faceFn,hji]
  unfold atFace
  rw [hh,erase_insert_of_ne hji.symm]
  exact after (S.erase j) i (fun h => hi (mem_erase.mp h).2) _ p y

theorem step (S : Finset I) (i : I) (hi : i ∉ S) (hg : Missing g) (hν : Missing ν)
    (h : ∀ j z x, |g j z x| ≤ ν j z x) :
    0 ≤ average (integrand F g ν (insert i S)) ∧
    average (integrand F g ν S)^2 ≤ average (block S (ν i)) *
      average (integrand F g ν (insert i S)) := by
  apply doubling i _ _ _ (front S i (g i)) (front S i (ν i)) (other F g ν S i)
    _ (cut F g ν S i hi hg) (join F g ν S i hi hν) (front_eq ν S i hν)
  intro p
  unfold front branch block
  rw [abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => h i _ _)

end Progressions.Terminal
