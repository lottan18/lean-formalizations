import Squares.Witness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main theorem statements

The definitions below state the three principal claims. Their proofs are
`Squares.upperBoundClaim`, `Squares.LowerTheorem.lowerBoundClaim`, and
`Squares.sarkozyClaim`, in the endpoint modules `UpperTheorem` and `LowerTheorem`.
-/

noncomputable section

namespace Squares

def decayScale (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))

/-- The upper bound, Theorem 1.1. -/
def UpperBoundClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ a₀ : ℝ, ∃ a : ℕ → ℝ,
      IsSquareWitness (Nat.sqrt N) a₀ a ∧
      0 ≤ a₀ ∧ a₀ ≤ Real.exp (-c * decayScale N)

/-- The lower bound, Theorem 1.3. -/
def LowerBoundClaim : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ a₀ : ℝ, ∀ a : ℕ → ℝ, IsSquareWitness (Nat.sqrt N) a₀ a →
      Real.exp (-C * decayScale N) ≤ a₀

/-- No positive square is an integer difference of elements of `A`. -/
def SquareDifferenceFree (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ n : ℕ, 0 < n → x - y ≠ (n : ℤ)^2

/-- The square-difference-free cardinality bound, Corollary 1.2. -/
def SarkozyClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) → SquareDifferenceFree A →
      (A.card : ℝ) ≤ (N : ℝ) * Real.exp (-c * decayScale N)

end Squares
