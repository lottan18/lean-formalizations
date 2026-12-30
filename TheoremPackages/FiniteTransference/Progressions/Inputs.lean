import Progressions.KKLScale
import Progressions.Terminal

/-! The three estimates used by the repaired argument. Each is an explicit
premise. PET has no quantifier over the order of products of dual tests.
The two rectangular forms estimates have fixed dimensions and separate
accuracy parameters from the sieve exponent. -/
open Filter
noncomputable section
namespace Progressions.Reference
open Progressions.Dual Progressions.Repair Progressions.Forms

/-- Bounded-input cyclic corollary of Kravitz–Kuca–Leng, arXiv:2407.08636,
Theorem 1.10 and Lemma 3.5(v),(vi). Includes the endpoint and boundary
conversions for the cyclic formulation. -/
def KKL : Prop :=
  ∀ d m s : ℕ, 0 < d → 0 < m → 0 < s → ∃ t : ℕ, 0 < t ∧
    ∀ a : ℝ, 0 < a → ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ H : ℕ in atTop, ∀ M N V : ℕ, ∀ [NeZero N], 0 < V →
    3*H ≤ M → H^(m+1)*M*V ≤ N →
    ∀ (Q : Slopes s d) (μ : Fin s → PET.Mon), Eligible m V Q → Selection Q μ →
      Concatenation M H (variableBox N H m Q) (fixedBox N t Q μ) a κ

def ForScales (f : ℝ → ℕ → Prop) : Prop :=
  ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ → ∀ᶠ h : ℕ in atTop, f u h

variable {d k : ℕ}

/-- The required output of the generalized von Neumann argument
(§3, Corollary 3.1), recording the actual pivot history of each slope.
The unit vector is allowed for padding, e.g. an empty family. -/
def PETBound (P : Family d k) (T : Finset ℕ) (w : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ m s C : ℕ, 0 < m ∧ 0 < s ∧ ForScales fun u h =>
  ∀ τ : ℝ, 0 < τ → ∃ θ : ℝ, 0 < θ ∧
  ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)], ∀ b ∈ residues d T (modulus w X),
    ∃ Q : Slopes s d, Produced P (modulus w X) m Q ∧
      (∀ j, ∃ i, Q j i ≠ 0) ∧
      (∀ j i z, |MvPolynomial.coeff z (Q j i)| ≤ ((modulus w X ^ C : ℕ):ℤ)) ∧
      VonNeumann P (modulus w X) (stepLimit (h^2) (size w X)) (stepLimit (2*h^2) (size w X))
        (variableBox (size w X) (stepLimit h (size w X)) m Q)
        (majorant T χ (modulus w X) u b) θ τ

/-- A forms estimate on a specific list of vertices, with either
a scalar base point or a vector base point. -/
abbrev Test (d : ℕ) :=
  {N : ℕ} → [NeZero N] → {A U : Type} → [Fintype A] → (A → U → Box d N) →
    ℕ → (ℝ → ℝ) → ℝ → Vec d → ℝ → Prop

def full (d : ℕ) (T : Finset ℕ) : Test d :=
  fun {_} [_] {_ _} [_] a W χ u b γ => Uniform a (majorant T χ W u b) γ

def Rectangles (d : ℕ) (T : Finset ℕ) (w : ℝ) (χ : ℝ → ℝ) (test : Test d) : Prop :=
  ∀ m s C t : ℕ, 0 < m → 0 < s → 0 < t → ForScales fun u h =>
  ∀ γ : ℝ, 0 < γ → ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)],
    ∀ b ∈ residues d T (modulus w X),
    ∀ (Q : Slopes s d) (μ : Fin s → PET.Mon),
    Eligible m (modulus w X ^ C) Q → Selection Q μ →
    let H := stepLimit h (size w X)
    let M := stepLimit (h^2) (size w X)
    let q := variableBox (size w X) H m Q
    let v := fixedBox (size w X) t Q μ
    test (mixedShift M H.sqrt q v) (modulus w X) χ u b γ ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ 4 →
      test (Axis.groupShift (I:=I) (allShifts M q)) (modulus w X) χ u b γ

end Progressions.Reference
