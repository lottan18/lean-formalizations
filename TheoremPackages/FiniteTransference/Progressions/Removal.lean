import Progressions.VonNeumann
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open GCS
variable {I J Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Z]

variable {Y : Type*} [Fintype Y]
variable (f ρ : Form I J Z) (u : Form I J (Z × Y)) (ν : I → Form I J (Z × Y))

def core (z : Z × Y) (x : I → J) := f z.1 x * u z x

def remaining (p : Env I J Z) :=
  average fun y => weighted u ν (p.1,(p.2,y))

/-- Separate the distinguished vertex in (3.29) and take the inner y
average of the other factors as in (3.30). -/
theorem separate_root :
    average (weighted (core f u) ν) =
      average (fun p => block univ f p * remaining u ν p) := by
  rw [av_prod,av_prod]
  congr 1
  funext t
  rw [av_prod]
  congr 1
  funext z
  rw [remaining,← average_const_mul]
  congr 1
  funext y
  simp only [weighted,block,core,prod_mul_distrib,mul_assoc]

variable {Ω : Type*} [Fintype Ω]

def moment (ρ w : Ω → ℝ) (j : ℕ) := average fun p => ρ p * w p ^ j

theorem variance (ρ w : Ω → ℝ) :
    average (fun p => ρ p * (w p - 1)^2) =
      moment ρ w 2 - 2 * moment ρ w 1 + moment ρ w 0 := by
  unfold moment average
  rw [← mul_div_assoc,← sub_div,← add_div,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-- Weighted Cauchy–Schwarz gives exactly the three moments in (3.31).
No independence of the two copies of the common parameters is needed. -/
theorem remove (F ρ w : Ω → ℝ) (h : ∀ p, |F p| ≤ ρ p) :
    |average (fun p => F p * w p) - average F| ^ 2 ≤
      moment ρ w 0 * (moment ρ w 2 - 2 * moment ρ w 1 + moment ρ w 0) := by
  have hh := weighted_average_pairing_sq_le ρ F (fun p => w p - 1)
    (fun p => (abs_nonneg _).trans (h p)) h
  have he : average (fun p => F p * (w p - 1)) =
      average (fun p => F p * w p) - average F := by
    simp only [average,mul_sub,mul_one,sum_sub_distrib,sub_div]
  rw [he,variance] at hh
  have hz : moment ρ w 0 = average ρ := by simp [moment]
  rw [sq_abs,hz]
  rw [hz] at hh
  exact hh

theorem estimate (h : ∀ z x, |f z x| ≤ ρ z x) :
    let M := moment (block univ ρ) (remaining u ν)
    |average (weighted (core f u) ν) - average (block univ f)| ^ 2 ≤
      M 0 * (M 2 - 2*M 1 + M 0) := by
  dsimp only
  rw [separate_root]
  apply remove
  intro p
  unfold block
  rw [abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => h _ _)

end Progressions.Terminal
