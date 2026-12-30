import Progressions.Corners
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open GCS
variable {I J Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Z]

variable [Nonempty J]
abbrev Split (i : I) (J Z : Type*) := RestEnv i J Z → J → ℝ

theorem one_side (i : I) (A : Env I J Z → ℝ) (G : RestEnv i J Z → ℝ) (F : Split i J Z)
    (h : ∀ p y, A (splitEquiv i (p,y)) = G p * F p y.1) :
    average A = average (fun p => G p * average (F p)) := by
  rw [← average_equiv (splitEquiv i),av_prod]
  congr 1
  funext p
  simp only [h]
  rw [average_const_mul,av_prod]
  simp only [average_const]

theorem two_sides (i : I) (B : Env I J Z → ℝ) (U : RestEnv i J Z → ℝ) (F : Split i J Z)
    (h : ∀ p y, B (splitEquiv i (p,y)) = U p * (F p y.1 * F p y.2)) :
    average B = average (fun p => U p * average (F p)^2) := by
  rw [← average_equiv (splitEquiv i),av_prod]
  congr 1
  funext p
  simp only [h,average_const_mul,av_mul,sq]

theorem doubling (i : I) (A B W : Env I J Z → ℝ) (G U : RestEnv i J Z → ℝ) (F : Split i J Z)
    (hg : ∀ p, |G p| ≤ U p)
    (ha : ∀ p y, A (splitEquiv i (p,y)) = G p * F p y.1)
    (hb : ∀ p y, B (splitEquiv i (p,y)) = U p * (F p y.1 * F p y.2))
    (hw : ∀ p y, W (splitEquiv i (p,y)) = U p) :
    0 ≤ average B ∧ average A^2 ≤ average W * average B := by
  have we : average W = average U := by
    rw [← average_equiv (splitEquiv i),av_prod]
    simp only [hw,average_const]
  have hu : ∀ p, 0 ≤ U p := fun p => (abs_nonneg _).trans (hg p)
  rw [one_side i A G F ha,two_sides i B U F hb,we]
  exact ⟨average_nonneg _ (fun p => mul_nonneg (hu p) (sq_nonneg _)),
    weighted_average_pairing_sq_le _ _ _ hu hg⟩

theorem mono_block [Nonempty Z] (S : Finset I) (i : I) (hi : i ∉ S)
    (F : Form I J Z) :
    average (block S F)^2 ≤ average (block (insert i S) F) := by
  have hx := doubling i (block S F) (block (insert i S) F) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (branch S i F) (fun _ => by simp)
    (fun p y => by rw [one_mul,before S i hi])
    (fun p y => by rw [one_mul,after S i hi]) (fun _ _ => rfl)
  simpa [average_const] using hx.2

end Progressions.Terminal
