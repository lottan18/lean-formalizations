import OddPowers.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The two pointwise arc estimates used in §3
The major approximation uses the actual complete sum divided by q.
The minor estimate is expressed in terms of a reduced rational. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace OddPowers

def complete (k q : ℕ) [NeZero q] (a : ℤ) : ℂ :=
  ∑ r : ZMod q, ZMod.stdAddChar ((a:ZMod q)*r^k)

/-- Reflection of residues, equation (1.8). -/
theorem complete_real {k q : ℕ} [NeZero q] (a : ℤ) (hk : Odd k) :
    conj (complete k q a) = complete k q a := by
  rw [complete,map_sum]
  refine (sum_congr rfl (g:=fun r : ZMod q => ZMod.stdAddChar ((a:ZMod q)*(-r)^k))
    (fun r _ => ?_)).trans (Equiv.sum_comp (Equiv.neg (ZMod q))
      (fun r => ZMod.stdAddChar ((a:ZMod q)*r^k)))
  rw [hk.neg_pow,mul_neg,AddChar.map_neg_eq_conj]

def main (k s q : ℕ) [NeZero q] (a : ℤ) := ((complete k q a / q)^s).re

theorem main_nonneg {k s q : ℕ} [NeZero q] (hk : Odd k) (hs : Even s) (a : ℤ) :
    0 ≤ main k s q a := by
  have he : ((complete k q a).re:ℂ) = complete k q a :=
    Complex.conj_eq_iff_re.mp (complete_real a hk)
  rw [main,← he,← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_pow,
    Complex.ofReal_re]
  exact hs.pow_nonneg _

theorem main_one (k s : ℕ) : main k s 1 0 = 1 := by
  simp [main,complete]

/-- The common error term in (2.11) and (4.2). -/
def Major (k s : ℕ) (w : ℕ → ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N q : ℕ) [NeZero q], 0 < N → ∀ (a : ℤ) (α : ℝ),
      |transform (w N) α - main k s q a * (N:ℝ) * F (N*(α-a/q))| ≤
        C * (N:ℝ)^(1-(k:ℝ)⁻¹) * (q:ℝ)^(1/2+ε) *
          (1+N*|α-a/q|)^((1:ℝ)/2)

/-- (2.26) with τ=sσ, or the final estimate of §4 with τ=σ.
Reparameterize the arbitrary exponent δ/k as ε. -/
def Minor (k : ℕ) (w : ℕ → ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 0 < N → ∀ α : ℝ, ∀ r : ℚ, |α-r| ≤ 1/(r.den:ℝ)^2 →
      |transform (w N) α| ≤ C * (N:ℝ)^(1+ε) *
        (1/(r.den:ℝ) + 1/(N:ℝ)^(k:ℝ)⁻¹ + (r.den:ℝ)/N)^τ

def save (k : ℕ) (τ : ℝ) := (k:ℝ)⁻¹ * min τ (1/2)

/-- Uniform positive power saving including the dependence on ε. -/
def Upper (k s : ℕ) (τ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    ∀ A ⊆ Icc 1 N, Avoids k s A → (A.card:ℝ) ≤ C * (N:ℝ)^(1-save k τ+ε)

end OddPowers
