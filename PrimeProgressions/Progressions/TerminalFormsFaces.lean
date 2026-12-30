import Progressions.TerminalFormsMoment

/-! The face products and the second-moment error in the terminal estimate. -/
open Finset Polynomial PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Progressions.Dual GCS Reference
variable {ι : Type} {d s j n H B M N : ℕ} {u t : Finset ι} {r : ι} {p : ι → Y d}



def faceIndex (u t : Finset ι) (γ : Fin s) (v : ↥(corners (univ.erase γ))) :
    Index u t s 1 := .inr (0,.inr ⟨γ,v⟩)

def faceList (n : ℕ) (t : Finset ι) (p : ι → Y d) (e : Labels u r s) (γ : Fin s)
    (v : ↥(corners (univ.erase γ))) := list n p e (faceIndex u t γ v)

variable (p : ι → Y d) (e : Labels u r s) (ρ : Box d N → ℝ)

theorem faceList_varies (hu : TerminalData u t p r) (hs : Scoped n p) (γ : Fin s)
    {v w : ↥(corners (univ.erase γ))} (hne : v ≠ w) (i : Fin d) (c : ℤ) :
    faceList n t p e γ v i - faceList n t p e γ w i ≠ MvPolynomial.C c := by
  apply list_varies e hu hs _ i c
  simpa [faceIndex] using hne

variable [NeZero N]

theorem faces_eq (hu : TerminalData u t p r) (n H B M : ℕ) :
    terminalFaces B M H n p e ρ =
      ∏ γ, rectAverage B M H (faceList n t p e γ) ρ := by
  unfold terminalFaces faces
  refine prod_congr rfl fun γ _ => ?_
  rw [av_prod,rectAverage]
  refine congrArg average (funext fun z => ?_)
  rw [av_prod,av_prod]
  refine congrArg average (funext fun h => ?_)
  conv_lhs => rw [average_comm,← average_equiv (Equiv.funUnique (Fin 1) (Fin M))]
  refine congrArg average (funext fun y => ?_)
  exact congrArg average (funext fun x => (active_product p e ρ hu h z y 0 γ x).symm)

theorem error_eq (hu : TerminalData u t p r) (n H B M : ℕ) :
    terminalError B M H n t p e ρ =
      let m := fun j => rectAverage B M H (list (t:=t) (j:=j) n p e) ρ
      Real.sqrt (m 0 * (m 2 - 2 * m 1 + m 0)) := by
  unfold terminalError removed
  simp only [moment_eq p e ρ hu]

end Progressions.Terminal.Forms
