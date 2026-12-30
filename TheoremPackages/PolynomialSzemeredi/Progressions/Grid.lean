import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Coefficient grids and the exact polynomial lift

The finite recurrence hypothesis below is the explicit combinatorial input.
Every theorem after it is proved from that input and an actual cardinally dense
set of occupied grid indices. No prime distribution result is assumed here.
-/

namespace PrimeLattice

abbrev GridIndex (d D : ℕ) := Fin d → Fin D → ℤ
abbrev DigitGrid (d D m : ℕ) := Fin d → Fin D → Fin m

def gridEmbed {d D m : ℕ} (v : DigitGrid d D m) : GridIndex d D :=
  fun i h => (v i h : ℤ)

def gridSum {D : ℕ} (W r : ℤ) (u : Fin D → ℤ) : ℤ :=
  ∑ h : Fin D, u h * W ^ h.val * r ^ (h.val + 1)

def gridShift {d D : ℕ} (z c : GridIndex d D) (t : ℤ) : GridIndex d D :=
  fun i h => z i h + c i h * t ^ (h.val + 1)

noncomputable def coefficientPolynomial {D : ℕ} (c : Fin D → ℤ) : Polynomial ℤ :=
  ∑ h : Fin D, Polynomial.monomial (h.val + 1) (c h)

@[simp] theorem coefficientPolynomial_eval {D : ℕ} (c : Fin D → ℤ) (y : ℤ) :
    (coefficientPolynomial c).eval y = ∑ h : Fin D, c h * y ^ (h.val + 1) := by
  simp [coefficientPolynomial, Polynomial.eval_finsetSum]

@[simp] theorem coefficientPolynomial_eval_zero {D : ℕ} (c : Fin D → ℤ) :
    (coefficientPolynomial c).eval 0 = 0 := by
  simp

/-- Every polynomial vanishing at zero is represented by a sufficiently long coefficient grid. -/
theorem coefficientPolynomial_of_coeff {D : ℕ} (P : Polynomial ℤ)
    (hzero : P.eval 0 = 0) (hdegree : P.natDegree ≤ D) :
    coefficientPolynomial (fun h : Fin D => P.coeff (h.val + 1)) = P := by
  classical
  have hp := P.as_sum_range' (D + 1) (Nat.lt_succ_of_le hdegree)
  rw [Finset.sum_range_succ'] at hp
  have hc : P.coeff 0 = 0 := P.coeff_zero_eq_eval_zero.trans hzero
  change (∑ h : Fin D, Polynomial.monomial (h.val + 1) (P.coeff (h.val + 1))) = P
  calc
    _ = ∑ n ∈ Finset.range D, Polynomial.monomial (n + 1) (P.coeff (n + 1)) :=
      Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial (n + 1) (P.coeff (n + 1))) D
    _ = P := by simpa [hc] using hp.symm

/-- A concrete common degree bound for every polynomial in a finite vector family. -/
def commonPolynomialDegree {d k : ℕ} (Q : Fin k → Fin d → Polynomial ℤ) : ℕ :=
  ∑ j : Fin k, ∑ i : Fin d, (Q j i).natDegree

theorem natDegree_le_commonPolynomialDegree {d k : ℕ}
    (Q : Fin k → Fin d → Polynomial ℤ) (j : Fin k) (i : Fin d) :
    (Q j i).natDegree ≤ commonPolynomialDegree Q := by
  calc
    (Q j i).natDegree ≤ ∑ a : Fin d, (Q j a).natDegree :=
      Finset.single_le_sum (f := fun a : Fin d => (Q j a).natDegree)
        (fun a _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ b : Fin k, ∑ a : Fin d, (Q b a).natDegree :=
      Finset.single_le_sum (f := fun b : Fin k => ∑ a : Fin d, (Q b a).natDegree)
        (fun b _ => Nat.zero_le _) (Finset.mem_univ j)

/-- No representation hypothesis is needed for an arbitrary finite zero-constant family. -/
theorem common_coefficient_representation {d k : ℕ}
    (Q : Fin k → Fin d → Polynomial ℤ) (hzero : ∀ j i, (Q j i).eval 0 = 0) :
    ∀ j i, coefficientPolynomial
      (fun h : Fin (commonPolynomialDegree Q) => (Q j i).coeff (h.val + 1)) = Q j i := by
  intro j i
  exact coefficientPolynomial_of_coeff (Q j i) (hzero j i)
    (natDegree_le_commonPolynomialDegree Q j i)

theorem gridSum_add {D : ℕ} (W r : ℤ) (u v : Fin D → ℤ) :
    gridSum W r (fun h => u h + v h) = gridSum W r u + gridSum W r v := by
  simp [gridSum, add_mul, Finset.sum_add_distrib]

/-- Exact integral lift; no division by `W` is needed. -/
theorem grid_lift {D : ℕ} (W r t : ℤ) (z c : Fin D → ℤ) :
    W * (gridSum W r (fun h => z h + c h * t ^ (h.val + 1)) - gridSum W r z) =
      (coefficientPolynomial c).eval (W * r * t) := by
  rw [gridSum_add]
  simp only [add_sub_cancel_left, coefficientPolynomial_eval, gridSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [mul_pow, pow_succ]
  ring

def PolynomialGridRecurrence {d D k : ℕ} (m : ℕ) (ρ : ℝ)
    (c : Fin k → GridIndex d D) : Prop :=
  ∀ E : Finset (DigitGrid d D m),
    ρ * (Fintype.card (DigitGrid d D m) : ℝ) ≤ (E.card : ℝ) →
    ∃ z : GridIndex d D, ∃ t : ℕ, 0 < t ∧
      ∀ j : Fin k, ∃ v ∈ E, gridEmbed v = gridShift z (c j) (t : ℤ)

end PrimeLattice
