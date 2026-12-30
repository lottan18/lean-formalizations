import Progressions.SelbergDensity

/-! # Scalar congruences with a separate residue at each site

The residue at a site may exceed W. In particular, at (v,t) in a
generalized twin pattern it is b+t, with t in the admissible tuple.
-/

open Finset PrimeLattice.IndependentBases
noncomputable section
namespace Progressions.Selberg

variable {α : Type}

def siteDensity (W : ℕ) (b : α → ℕ) (h : α → ℤ) (p : ℕ) (S : Finset α) : ℝ :=
  average fun x : Fin p => if ∀ i ∈ S, (p:ℤ) ∣ W * (x.val + h i) + b i then (1:ℝ) else 0

def siteShifts (W : ℕ) (b : α → ℕ) (h : α → ℤ) : α → ℤ := fun i => (W:ℤ) * h i + b i

variable [Fintype α]

def siteCyclic (N : ℕ) [NeZero N] (χ : ℝ → ℝ) (W : ℕ) (b : α → ℕ) (R : ℝ)
    (h : α → ℤ) :=
  average fun x : ZMod N => ∏ i, localWeight χ W R (W * (x + (h i : ZMod N)).val + b i)

end Progressions.Selberg
