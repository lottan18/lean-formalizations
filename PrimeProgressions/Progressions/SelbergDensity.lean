import Progressions.TwinFormsBoundary

/-! # Local factors of the Selberg divisor sum in (2.6) -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.BoxDuals
noncomputable section
namespace Progressions.Selberg

variable {α : Type} [Fintype α]

def active (D : α → ℕ × ℕ) (p : ℕ) : Finset α :=
  univ.filter fun i => p ∣ (D i).1 ∨ p ∣ (D i).2

def localDensity (W b : ℕ) (h : α → ℤ) (p : ℕ) (S : Finset α) : ℝ :=
  average fun x : Fin p => if ∀ i ∈ S, (p:ℤ) ∣ W * (x.val + h i) + b then (1:ℝ) else 0

def modulus (D : α → ℕ × ℕ) := ∏ i, (D i).1 * (D i).2

def density (W b : ℕ) (h : α → ℤ) (D : α → ℕ × ℕ) :=
  ∏ p ∈ (modulus D).primeFactors, localDensity W b h p (active D p)

def coeff (χ : ℝ → ℝ) (R : ℝ) (d : ℕ) :=
  (ArithmeticFunction.moebius d : ℝ) * χ (log d / log R)

def multiplier (χ : ℝ → ℝ) (R : ℝ) (D : α → ℕ × ℕ) :=
  ∏ i, coeff χ R (D i).1 * coeff χ R (D i).2

open scoped Classical in
def tuples (α : Type) [Fintype α] (R : ℝ) : Finset (α → ℕ × ℕ) :=
  Fintype.piFinset fun _ => Icc 1 ⌊R⌋₊ ×ˢ Icc 1 ⌊R⌋₊

def main (χ : ℝ → ℝ) (W b : ℕ) (R : ℝ) (h : α → ℤ) :=
  scale W R ^ Fintype.card α *
    ∑ D ∈ tuples α R, multiplier χ R D * density W b h D

def cyclic (N : ℕ) [NeZero N] (χ : ℝ → ℝ) (W b : ℕ) (R : ℝ) (h : α → ℤ) :=
  average fun x : ZMod N => ∏ i, localWeight χ W R (W * (x + (h i : ZMod N)).val + b)

end Progressions.Selberg
