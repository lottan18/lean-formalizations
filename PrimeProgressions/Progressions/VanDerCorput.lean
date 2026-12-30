import Progressions.Rebase
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.PET
open Terminal GCS
variable {Z : Type*} [Fintype Z] {M H : ℕ}

def value (G : Z → ℝ) (F : Z → ℤ → ℝ) (y : ℤ) :=
  average (fun z => G z * F z y)

def smooth (H : ℕ) (F : Z → ℤ → ℝ) (z : Z) (y : ℤ) :=
  average (fun h : Fin H => F z (y + (h.val+1:ℕ)))

def doubled (H : ℕ) (U : Z → ℝ) (F : Z → ℤ → ℝ) (y : ℤ) :=
  average (fun z => U z * average (fun h : Fin H => average (fun h' : Fin H =>
    F z (y + (h.val+1:ℕ)) * F z (y + (h'.val+1:ℕ)))))

theorem square_smooth (U : Z → ℝ) (F : Z → ℤ → ℝ) (y : ℤ) :
    doubled H U F y = average (fun z => U z * (smooth H F z y)^2) := by
  unfold doubled smooth
  simp only [average_const_mul,average_mul_const,sq]

theorem smooth_eq (G : Z → ℝ) (F : Z → ℤ → ℝ) :
    Terminal.window M (value G (smooth H F)) =
    average (fun h : Fin H => Terminal.window M (fun y => value G F (y+(h.val+1:ℕ)))) := by
  simp only [window_eq]
  rw [average_comm (fun h : Fin H => fun y : Fin M =>
    value G F ((y.val:ℤ)+1+(h.val+1:ℕ)))]
  congr 1
  funext y
  unfold value smooth
  symm
  rw [average_comm]
  simp only [average_const_mul]

theorem prepare [NeZero H] {C : ℝ} (hC : 0 ≤ C)
    (G : Z → ℝ) (F : Z → ℤ → ℝ) (h : ∀ y, |value G F y| ≤ C) :
    |Terminal.window M (value G F) - Terminal.window M (value G (smooth H F))| ≤ 2*H*C/M := by
  have hs (z : Fin H) := (tails (M:=M) (z.val+1) _ h).trans
    (show 2*((z.val+1:ℕ):ℝ)*C/M ≤ 2*H*C/M by gcongr; exact z.isLt)
  rw [smooth_eq,← average_const (X:=Fin H) (Terminal.window M (value G F))]
  unfold average
  rw [← sub_div,← sum_sub_distrib]
  exact (abs_average_le_average_abs _).trans ((average_mono hs).trans_eq (average_const _))

theorem weighted_step [NeZero M] (G U : Z → ℝ) (F : Z → ℤ → ℝ)
    (hg : ∀ z, |G z| ≤ U z) :
    Terminal.window M (value G (smooth H F)) ^ 2 ≤ average U * Terminal.window M (doubled H U F) := by
  let r (p : Fin M × Z) := smooth H F p.2 ((p.1.val:ℤ)+1)
  have h := weighted_average_pairing_sq_le (fun p : Fin M × Z => U p.2) (fun p => G p.2) r
    (fun _ => (abs_nonneg _).trans (hg _)) (fun _ => hg _)
  simp only [av_prod,average_const] at h
  rw [window_eq,window_eq]
  simp only [square_smooth]
  exact h

/-- (3.19)–(3.22) with the actual mass of the stationary majorant,
a finite boundary term, and no loss for signed functions. -/
theorem van_der_corput [NeZero H] [NeZero M] (G U : Z → ℝ) (F : Z → ℤ → ℝ)
    (hg : ∀ z, |G z| ≤ U z) {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, |value G F y| ≤ C) :
    (max (|Terminal.window M (value G F)| - 2*H*C/M) 0)^2 ≤
      average U * Terminal.window M (doubled H U F) := by
  apply le_trans _ (weighted_step G U F hg)
  rw [← sq_abs (Terminal.window M (value G (smooth H F)))]
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le _ (abs_nonneg _)
  have ht := abs_sub_abs_le_abs_sub (Terminal.window M (value G F))
    (Terminal.window M (value G (smooth H F)))
  linarith [prepare (M:=M) (H:=H) hC G F h]

end Progressions.PET
