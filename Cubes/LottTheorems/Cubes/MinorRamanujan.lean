import LottTheorems.Cubes.ArithmeticMass
import LottTheorems.Cubes.Ramanujan
import LottTheorems.Cubes.WeightVariation
import Mathlib.Analysis.Fourier.ZMod

/-! # Removing the Ramanujan weight on the minor arcs

The last step in Lemma 4.3 of Fan–Lott–Magyar–Matolcsi–Ruzsa,
arXiv:2611.05267v2. We use the primitive characters of (16).
Their number φ(d) is bounded by the Möbius divisor sum in (30).
-/

namespace LottTheorems.Cubes
noncomputable section
open Finset

/-- Twisting the smooth cubic polynomial inserts a linear term in its phase. -/
theorem oscillatingWeight_mul_linearPhase (X θ ξ : ℝ) (n : ℕ) :
    oscillatingWeight X θ n * linearPhase ξ n =
      (smoothCubicWeight X n : ℂ) *
        Complex.exp (((2 * Real.pi * (θ * n^3 + ξ * n) : ℝ) : ℂ) * Complex.I) := by
  rw [oscillatingWeight, linearPhase, mul_assoc, ← Complex.exp_add]
  apply congrArg ((smoothCubicWeight X n : ℂ) * ·)
  apply congrArg Complex.exp
  push_cast
  ring

/-- Lemma 4.3. The exact rearrangement by primitive fractions r/d. -/
theorem ramanujan_twist_eq_primitive_sum {ι : Type*} (I : Finset ι)
    (m : ι → ℕ) (v : ι → ℂ) (S : Finset ℕ) (b : ℕ → ℝ)
    (hS : ∀ d ∈ S, d ≠ 0) :
    (∑ i ∈ I, v i * ((∑ d ∈ S, b d * ramanujanProduct d (m i) : ℝ) : ℂ)) =
      ∑ d ∈ S, (b d : ℂ) * ∑ r ∈ (range d).filter (d.Coprime ·),
        ∑ i ∈ I, v i * linearPhase ((r:ℝ) / d) (m i) := by
  simp_rw [Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm (s := (range d).filter (d.Coprime ·))]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul, ramanujanProduct_eq_primitive_sum (hS d hd)]
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Lemma 4.3. Count the primitive characters first, then bound the
resulting sum of b_d φ(d) by the Möbius divisor mass. -/
theorem norm_ramanujan_twist_le {ι : Type*} (I : Finset ι)
    (m : ι → ℕ) (v : ι → ℂ) (S : Finset ℕ) (b : ℕ → ℝ)
    (hS : ∀ d ∈ S, d ≠ 0) {B : ℝ}
    (h : ∀ ξ : ℝ, ‖∑ i ∈ I, v i * linearPhase ξ (m i)‖ ≤ B) :
    ‖∑ i ∈ I, v i * ((∑ d ∈ S, b d * ramanujanProduct d (m i) : ℝ) : ℂ)‖ ≤
      B * ∑ d ∈ S, |b d| * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d/f) : ℝ)| * f := by
  have hB := (norm_nonneg _).trans (h 0)
  rw [ramanujan_twist_eq_primitive_sum I m v S b hS]
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hφ : ‖∑ r ∈ (range d).filter (d.Coprime ·),
        ∑ i ∈ I, v i * linearPhase ((r:ℝ)/d) (m i)‖ ≤ (d.totient : ℝ) * B := by
    apply (norm_sum_le _ _).trans
    simpa only [sum_const, nsmul_eq_mul, Nat.totient] using
      (sum_le_sum (s := (range d).filter (d.Coprime ·)) (fun r _ ↦ h ((r:ℝ)/d)))
  apply (mul_le_mul_of_nonneg_left
    (hφ.trans (mul_le_mul_of_nonneg_right (totient_le_moebius_mass (hS d hd)) hB))
    (abs_nonneg (b d))).trans_eq
  ring

/-- Applying the finite Fourier inequality to the actual smooth weighted
cubic polynomial gives exactly A_R times the uniform twist bound. -/
theorem norm_minor_ramanujan_sum_le (X θ R : ℝ) {B : ℝ}
    (h : ∀ ξ : ℝ, ‖∑ n ∈ Finset.range ⌊X⌋₊,
      oscillatingWeight X θ (n+1) * linearPhase ξ (n+1)‖ ≤ B) :
    ‖∑ n ∈ Finset.range ⌊X⌋₊, oscillatingWeight X θ (n+1) *
      ((∑ d ∈ (Finset.Icc 1 ⌊R^3⌋₊).filter (fun d ↦ R⁻¹ ≤ coefficient d),
        coefficient d * ramanujanProduct d (n+1) : ℝ) : ℂ)‖ ≤ B * arithmeticMass R := by
  let S := (Finset.Icc 1 ⌊R^3⌋₊).filter (fun d ↦ R⁻¹ ≤ coefficient d)
  have hd (d : ℕ) (hd : d ∈ S) : d ≠ 0 :=
    Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have habs (d : ℕ) (hmem : d ∈ S) : |coefficient d| = coefficient d :=
    abs_of_pos (coefficient_bounds (hd d hmem)).1
  apply (norm_ramanujan_twist_le (Finset.range ⌊X⌋₊) (fun n ↦ n+1)
    (fun n ↦ oscillatingWeight X θ (n+1)) S coefficient hd h).trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro d hmem
  rw [habs d hmem]

end
end LottTheorems.Cubes

