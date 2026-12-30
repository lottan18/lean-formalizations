import OddPowers.VMVTJetsDefs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
## A finite formulation of the critical mean value estimate

We adapt the lower-degree and bilinear induction of Guo, Li, Yung and
Zorin-Kranich, arXiv:1912.09798, §§3–4, to residue classes. The arithmetic
version of the lower-degree step comes from nested efficient congruencing.
The ambient space is finite. The extra nonnegative weight records the
second factor of a mixed moment during the lower-degree induction.
-/
noncomputable section
open Finset
namespace OddPowers.VMVT


def tri (d : ℕ) := d*(d+1)/2
def power (d : ℕ) := d*(d+1)

lemma twice_tri (d : ℕ) : 2 * tri d = power d := by
  have h : Even (d*(d+1)) := by simpa using Nat.even_mul_succ_self d
  obtain ⟨x,hx⟩ := h
  unfold tri power
  rw [hx]
  omega

lemma power_mono {a b : ℕ} (h : a ≤ b) : power a ≤ power b :=
  Nat.mul_le_mul h (Nat.succ_le_succ h)

lemma tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  have := power_mono h
  rw [← twice_tri,← twice_tri] at this
  omega

variable {Ω : Type} [Fintype Ω]

def phase (p n : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z / (p:ℂ)^n)

def signal (f : ℕ → Ω → ℂ) (S : Finset ℕ) (x : Ω) := ∑ i ∈ S, f i x
def mass (μ : ℕ → ℝ) (S : Finset ℕ) := ∑ i ∈ S, μ i

def energy (d : ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (S : Finset ℕ) :=
  ∑ x, w x * ‖signal f S x‖ ^ power d

def mix (d l : ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (A B : Finset ℕ) :=
  ∑ x, w x * (‖signal f A x‖ ^ power l * ‖signal f B x‖ ^ (power d - power l))

/-- A single residue class modulo p^a. -/
def Ball (p a : ℕ) (t : ℕ → ℕ) (S : Finset ℕ) :=
  ∃ u : ℕ, ∀ i ∈ S, t i % p^a = u

def Apart (p : ℕ) (t : ℕ → ℕ) (A B : Finset ℕ) :=
  ∀ i ∈ A, ∀ j ∈ B, t i % p ≠ t j % p

/-- Multiplication by a phase is a change of the variable of summation,
up to a common scalar of norm one. -/
def Moves (p n : ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (S : Finset ℕ) (e : ℕ → ℤ) : Prop :=
  ∃ (σ : Equiv.Perm Ω) (u : ℂ), ‖u‖ = 1 ∧ (∀ x, w (σ x) = w x) ∧
    ∀ i ∈ S, ∀ x, f i (σ x) = u * phase p n (e i) * f i x

def Rich (p d H : ℕ) (t : ℕ → ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (S : Finset ℕ) : Prop :=
  ∃ F, Standard p d F ∧ ∀ j ∈ Icc 1 d, ∀ r : ℤ,
    Moves p (d*H) w f S fun i => r * (F j).eval (t i : ℤ)

def Blocks (p d H : ℕ) (t : ℕ → ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (S : Finset ℕ)
    (μ : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ T ⊆ S, Ball p H t T → energy d w f T ≤ E * mass μ T ^ tri d

def Linear (p d H : ℕ) (L : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (t : ℕ → ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ)
    (S : Finset ℕ) (μ : ℕ → ℝ) (E : ℝ), (∀ x, 0 ≤ w x) → (∀ i, 0 ≤ μ i) →
    0 ≤ E → Rich p d H t w f S → Blocks p d H t w f S μ E →
    energy d w f S ≤ L * E * mass μ S ^ tri d

def Loss (p d : ℕ) (η : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ H, Linear p d H (C * Real.exp (η * H))

def Critical (p d : ℕ) := ∀ ε : ℝ, 0 < ε → Loss p d ε

end OddPowers.VMVT
end

