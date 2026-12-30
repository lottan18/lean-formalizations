import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two prime progression papers. The target statements record the step size,
the order of the quantifiers and the precise finite ambient sets. -/
open Finset Filter Polynomial
noncomputable section
namespace Progressions

abbrev Vec (d : ℕ) := Fin d → ℕ
abbrev Family (d k : ℕ) := Fin k → Fin d → Polynomial ℤ

def Vanishes {d k} (P : Family d k) : Prop := ∀ j i, (P j i).eval 0 = 0

def generalPosition {d k} (P : Family d k) : Prop :=
  ∀ a b : Fin k, a ≠ b → ∀ i i' : Fin d,
    (P a i - P b i).degree = (P a i' - P b i').degree

def vectorFamily {d k : ℕ} (P : Fin k → Polynomial ℤ) (v : Fin k → Fin d → ℤ) :
    Family d k := fun j i => P j * C (v j i)

def primeBox (d X : ℕ) : Finset (Vec d) := by
  classical
  exact (univ.image (fun v : Fin d → Fin (X + 1) => fun i => (v i).val)).filter
    (fun v => ∀ i, Nat.Prime (v i))

theorem mem_primeBox {d X : ℕ} (v : Vec d) :
    v ∈ primeBox d X ↔ (∀ i, Nat.Prime (v i)) ∧ ∀ i, v i ≤ X := by
  classical
  simp only [primeBox, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨w, rfl⟩, hp⟩
    exact ⟨hp, fun i => Nat.le_of_lt_succ (w i).isLt⟩
  · rintro ⟨hp, hb⟩
    exact ⟨⟨fun i => ⟨v i, Nat.lt_succ_of_le (hb i)⟩, rfl⟩, hp⟩

def inBox {d k} (P : Family d k) (A : Finset (Vec d)) (x : Vec d) (y : ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ 0 < y ∧ ∀ j, ∃ z ∈ A, ∀ i, (z i : ℤ) = (x i : ℤ) + (P j i).eval (y:ℤ)

def latticeTheorem : Prop :=
  ∀ d : ℕ, 0 < d → ∀ l : ℕ, ∀ P : Fin (l+1) → Polynomial ℤ,
  ∀ v : Fin (l+1) → Fin d → ℤ, (∀ j, (P j).eval 0 = 0) →
  generalPosition (vectorFamily P v) →
  ∃ L : ℕ, 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
  ∀ A : Finset (Vec d), A ⊆ primeBox d X →
  δ * ((primeBox d X).card : ℝ) ≤ A.card →
  ∃ x y, inBox (vectorFamily P v) A x y ∧ (y : ℝ) < Real.log X ^ L

namespace Twins

def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, a % p ≠ h % p

def Rough (n : ℕ) (R : ℝ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → R < p

def ambient (H : Finset ℕ) (m : ℕ) (ε : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n =>
    Rough (∏ h ∈ H, (n + h)) ((n:ℝ)^ε) ∧
    m + 1 ≤ (H.filter fun h => (n + h).Prime).card

def Count (H : Finset ℕ) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * N / Real.log N ^ H.card ≤ ((ambient H m ε N).card : ℝ)

def Pattern {k} (P : Fin k → Polynomial ℤ) (A : Finset ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ∀ j, ∃ z ∈ A, (z:ℤ) = (x:ℤ) + (P j).eval (y:ℤ)

def DenseConclusion (H : Finset ℕ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ k : ℕ, ∀ P : Fin k → Polynomial ℤ, (∀ j, (P j).eval 0 = 0) →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
  ∀ A : Finset ℕ, A ⊆ ambient H m ε N →
  δ * ((ambient H m ε N).card : ℝ) ≤ A.card → Pattern P A

def twinTheorem : Prop :=
  ∀ H : Finset ℕ, ∀ m : ℕ, ∀ ε : ℝ, Admissible H → 0 < ε →
    Count H m ε → DenseConclusion H m ε

def primeAt (a : ℤ) : Prop := ∃ p : ℕ, p.Prime ∧ (p:ℤ) = a

def ShiftConclusion (S : Finset ℕ) : Prop :=
  ∀ k : ℕ, ∀ P : Fin k → Polynomial ℤ, (∀ j, (P j).eval 0 = 0) →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ∀ h ∈ S, ∀ j, primeAt ((x:ℤ) + h + (P j).eval (y:ℤ))

def GapConclusion : Prop :=
  ∃ b : ℕ, 0 < b ∧ b ≤ 246 ∧ ∀ k : ℕ, ∀ P : Fin k → Polynomial ℤ,
  (∀ j, (P j).eval 0 = 0) → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
    ∀ j, primeAt ((x:ℤ) + (P j).eval (y:ℤ)) ∧ primeAt ((x:ℤ) + (P j).eval (y:ℤ) + b)

end Twins
end Progressions
