import Progressions.SelbergDensity
import Progressions.BadPrimePairs

/-! Complex local factors for the squared Selberg divisor sum.
Both selections of prime divisors are retained. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg

variable {α : Type} [Fintype α] [DecidableEq α]

def localFactor (W b : ℕ) (h : α → ℤ) (p : ℕ) (a c : α → ℂ) :=
  ∑ S : Finset α, ∑ T : Finset α,
    ((∏ i ∈ S, -a i) * (∏ i ∈ T, -c i)) * (localDensity W b h p (S ∪ T) : ℂ)

def ζLocal (p : ℕ) (a c : ℂ) : ℂ :=
  (1 - a/p)*(1 - c/p)/(1 - a*c/p)

def approximate (p : ℕ) (a c : α → ℂ) := ∏ i, ζLocal p (a i) (c i)

def shiftPower (p : ℕ) (z : ℂ) := (p:ℂ)^(-z)

def linearTerm (a c : ℂ) := a*c-a-c

def collide (p : ℕ) (h : α → ℤ) : Prop :=
  ∃ i j, i ≠ j ∧ (p:ℤ) ∣ h i - h j

end Progressions.Selberg

