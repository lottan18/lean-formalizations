import Squares

/-!
# The optimal van der Corput property for squares

Run `lake env lean ../PaperStatements.lean` in the `squares_lean` directory after building.
These three proofs check the original endpoints against independently written
statements.
-/

noncomputable section
namespace SquarePaper

open Finset

/-- A cosine polynomial with signed real coefficients and square frequencies ≤ N. -/
def P (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ n ∈ Icc 1 N.sqrt, a n * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)

def rate (c : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-c * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))

/-- Theorem 1.1. -/
theorem signedUpper :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ a₀ : ℝ, ∃ a : ℕ → ℝ,
        ((∀ θ : ℝ, 0 ≤ P N a₀ a θ) ∧ P N a₀ a 0 = 1) ∧
        0 ≤ a₀ ∧ a₀ ≤ rate c N :=
  Squares.upperBoundClaim

/-- Corollary 1.2. -/
theorem noSquareDifference :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset ℤ, A ⊆ Icc 1 (N : ℤ) →
      (∀ x ∈ A, ∀ y ∈ A, ∀ n : ℕ, 0 < n → x - y ≠ (n : ℤ)^2) →
      (A.card : ℝ) ≤ N * rate c N :=
  Squares.sarkozyClaim

/-- Theorem 1.3. -/
theorem signedLower :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a₀ : ℝ, ∀ a : ℕ → ℝ,
        ((∀ θ : ℝ, 0 ≤ P N a₀ a θ) ∧ P N a₀ a 0 = 1) →
        rate C N ≤ a₀ :=
  Squares.LowerTheorem.lowerBoundClaim

#print axioms signedUpper
#print axioms noSquareDifference
#print axioms signedLower

end SquarePaper
