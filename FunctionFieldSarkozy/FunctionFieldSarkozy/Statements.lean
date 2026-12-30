import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two assertions of Fan and Lott, arXiv 2510.27581v3, Theorem 1. -/

namespace FunctionFieldSarkozy
open Polynomial Filter Real
noncomputable section
variable {K : Type*} [Field K]

/-- This includes the zero polynomial, also for N = 0. -/
def Bounded (N : ℕ) (A : Finset K[X]) : Prop := ∀ f ∈ A, f.natDegree ≤ N

/-- All irreducible polynomials, with no leading coefficient restriction. -/
def Avoids (A : Finset K[X]) : Prop := ∀ f ∈ A, ∀ g ∈ A, ¬Irreducible (f - g + 1)

def gamma (K : Type*) [Field K] : ℝ := if ringChar K = 2 then 1 else 1/2

def Upper (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset K[X], Bounded N A → Avoids A →
      (A.card:ℝ) ≤ C * (Fintype.card K : ℝ)^(((N:ℝ)+1)*(11/12+ε))

def Lower (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ A : Finset K[X], Bounded N A ∧ Avoids A ∧
      Real.exp ((gamma K * log 2 - ε) * N * log (Fintype.card K : ℝ) /
        ((Fintype.card K : ℝ) * log (N:ℝ))) ≤ A.card

end
end FunctionFieldSarkozy
