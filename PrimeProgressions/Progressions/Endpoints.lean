import Progressions.Removal
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open GCS
variable {I J Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Z]

def window (M : ℕ) (f : ℤ → ℝ) :=
  (∑ j ∈ range M, f ((j:ℤ)+1)) / M

variable {C : ℝ} {M B : ℕ}

theorem tails (t : ℕ) (f : ℤ → ℝ) (hf : ∀ n, |f n| ≤ C) :
    |window M f - window M (fun y => f (y+t))| ≤ 2*t*C/M := by
  let g (j : ℕ) := f ((j:ℤ)+1)
  have he : (∑ j ∈ range M, g j) - (∑ j ∈ range M, g (t+j)) =
      (∑ j ∈ range t, g j) - (∑ j ∈ range t, g (M+j)) := by
    have h := (sum_range_add g M t).symm.trans
      ((congrArg (fun n => ∑ j ∈ range n, g j) (Nat.add_comm M t)).trans (sum_range_add g t M))
    linarith
  have hu (a : ℕ → ℕ) : |∑ j ∈ range t, g (a j)| ≤ t*C := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s:=range t) (fun j _ => hf ((a j:ℤ)+1)))
  have hh (j : ℕ) : f ((j:ℤ)+1+t) = g (t+j) := by
    unfold g
    rw [Nat.cast_add]
    congr 1
    ring
  unfold window
  simp only [hh]
  rw [← sub_div,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (∑ j ∈ range M, f ((j:ℤ)+1)) = ∑ j ∈ range M, g j from rfl,he]
  apply (abs_sub _ _).trans
  have ha := hu (fun i => i)
  have hb := hu (fun i => M+i)
  linarith

theorem translate_back (t : ℕ) (f : ℤ → ℝ) (hf : ∀ n, |f n| ≤ C) :
    |window M f - window M (fun y => f (y-t))| ≤ 2*t*C/M := by
  rw [abs_sub_comm]
  simpa only [add_sub_cancel_right] using tails (M:=M) t (fun y => f (y-t))
    (fun n => hf _)

theorem sample_shift [Nonempty Z] (t : Z → ℕ) (ht : ∀ z, t z ≤ B) (f : ℤ → ℝ)
    (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C) :
    |window M f - average (fun z => window M (fun y => f (y-t z)))| ≤ 2*B*C/M := by
  have hs (z : Z) := (translate_back (M:=M) (t z) f hf).trans
    (show 2*t z*C/M ≤ 2*B*C/M by gcongr;exact ht z)
  rw [← average_const (X:=Z) (window M f)]
  unfold average
  rw [← sub_div,← sum_sub_distrib]
  exact (abs_average_le_average_abs _).trans ((average_mono hs).trans_eq (average_const _))

end Progressions.Terminal
