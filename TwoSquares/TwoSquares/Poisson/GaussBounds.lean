/- Ported from the authors’ single-squares archive for Lean 4.33.1. See UPSTREAM.md. -/
import TwoSquares.Poisson.GaussAlgebra
import Mathlib.Tactic

/-!
# Square-root cancellation for primitive quadratic Gauss sums

The proof expands the squared norm, translates one summation variable,
uses character orthogonality, and bounds the remaining kernel by two elements.
Neither orthogonality nor the kernel bound is assumed.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace TwoSquares.Poisson.GaussBounds

open TwoSquares.Poisson.GaussAlgebra

variable {q : ℕ} [NeZero q]

lemma character_orthogonality (t : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (t * x)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

/-- The shifts remaining after orthogonality. -/
def criticalKernel (a : ZMod q) : Finset (ZMod q) :=
  univ.filter (fun h => 2 * a * h = 0)

/-- There are at most two solutions of `2h = 0` modulo any positive modulus. -/
lemma double_kernel_card_le_two :
    (univ.filter (fun h : ZMod q => 2 * h = 0)).card ≤ 2 := by
  have hs : univ.filter (fun h : ZMod q => 2 * h = 0) ⊆
      {0, ((q / 2 : ℕ) : ZMod q)} := by
    intro h hh
    have heq : -h = h := by
      rw [neg_eq_iff_add_eq_zero]
      simpa only [two_mul] using (mem_filter.mp hh).2
    rcases (ZMod.neg_eq_self_iff h).mp heq with hz | hv
    · simp [hz]
    · have hv' : h.val = q / 2 := by omega
      have hcast : h = ((q / 2 : ℕ) : ZMod q) := by
        rw [← ZMod.natCast_zmod_val h, hv']
      simp [hcast]
  exact (card_le_card hs).trans card_le_two

lemma critical_kernel_card_le_two (a : ZMod q) (ha : IsUnit a) :
    (criticalKernel a).card ≤ 2 := by
  have hs : criticalKernel a ⊆ univ.filter (fun h : ZMod q => 2 * h = 0) := by
    intro h hh
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    apply ha.mul_left_eq_zero.mp
    have hz := (mem_filter.mp hh).2
    convert hz using 1
    ring
  exact (card_le_card hs).trans double_kernel_card_le_two

/-- The exact squared-norm identity obtained by differencing. -/
theorem normSq_eq_kernel_sum (a b : ZMod q) :
    (Complex.normSq (quadraticLinearSum a b) : ℂ) =
      (q : ℂ) * ∑ h ∈ criticalKernel a, ZMod.stdAddChar (a * h^2 + b * h) := by
  have hexpand : (Complex.normSq (quadraticLinearSum a b) : ℂ) =
      ∑ y : ZMod q, ∑ x : ZMod q,
        ZMod.stdAddChar ((a * x^2 + b * x) - (a * y^2 + b * y)) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [quadraticLinearSum, map_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro y hy
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hexpand]
  calc
    (∑ y : ZMod q, ∑ x : ZMod q,
      ZMod.stdAddChar ((a * x^2 + b * x) - (a * y^2 + b * y))) =
      ∑ y : ZMod q, ∑ h : ZMod q,
        ZMod.stdAddChar ((a * (h+y)^2 + b * (h+y)) - (a*y^2+b*y)) := by
      apply sum_congr rfl
      intro y hy
      symm
      exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun h => rfl)
    _ = ∑ h : ZMod q, ZMod.stdAddChar (a*h^2+b*h) *
        ∑ y : ZMod q, ZMod.stdAddChar ((2*a*h)*y) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = (q : ℂ) * ∑ h ∈ criticalKernel a,
        ZMod.stdAddChar (a*h^2+b*h) := by
      simp only [character_orthogonality, criticalKernel, sum_filter, mul_sum]
      apply sum_congr rfl
      intro h hh
      split_ifs <;> simp [mul_comm]

/-- Primitive quadratic sums, with arbitrary linear term, satisfy the bound
`|S|² ≤ 2q`, including even moduli. -/
theorem primitive_norm_sq_le (a b : ZMod q) (ha : IsUnit a) :
    ‖quadraticLinearSum a b‖^2 ≤ 2 * (q : ℝ) := by
  have hnorm : ‖quadraticLinearSum a b‖^2 =
      ‖(Complex.normSq (quadraticLinearSum a b) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  rw [hnorm, normSq_eq_kernel_sum, norm_mul, Complex.norm_natCast]
  calc
    (q : ℝ) * ‖∑ h ∈ criticalKernel a, ZMod.stdAddChar (a*h^2+b*h)‖ ≤
      (q : ℝ) * ∑ h ∈ criticalKernel a, ‖ZMod.stdAddChar (a*h^2+b*h)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg q)
    _ = (q : ℝ) * (criticalKernel a).card := by simp
    _ ≤ (q : ℝ) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
      exact_mod_cast critical_kernel_card_le_two a ha
    _ = 2 * (q : ℝ) := by ring

theorem primitive_norm_le (a b : ZMod q) (ha : IsUnit a) :
    ‖quadraticLinearSum a b‖ ≤ Real.sqrt (2 * (q : ℝ)) :=
  Real.le_sqrt_of_sq_le (primitive_norm_sq_le a b ha)

/-- The precise normalized estimate used in the manuscript. -/
theorem primitive_normalized_norm_le (a b : ZMod q) (ha : IsUnit a) :
    ‖quadraticLinearSum a b / (q : ℂ)‖ ≤ Real.sqrt (2 / (q : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [norm_div, Complex.norm_natCast]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hq)).mpr
  calc
    ‖quadraticLinearSum a b‖^2 ≤ 2 * (q : ℝ) := primitive_norm_sq_le a b ha
    _ = (2 / (q : ℝ)) * (q : ℝ)^2 := by field_simp

theorem primitive_nat_normalized_norm_le (a b : ℕ) (ha : a.Coprime q) :
    ‖quadraticLinearSum (a : ZMod q) (b : ZMod q) / (q : ℂ)‖ ≤
      Real.sqrt (2 / (q : ℝ)) := by
  apply primitive_normalized_norm_le
  simpa using (ZMod.unitOfCoprime a ha).isUnit

/-- The linear-term-free estimate used for the arithmetic complete sums. -/
theorem quadratic_normalized_norm_le (a : ZMod q) (ha : IsUnit a) :
    ‖quadraticSum a / (q : ℂ)‖ ≤ Real.sqrt (2 / (q : ℝ)) := by
  simpa only [quadraticLinearSum_zero_linear] using primitive_normalized_norm_le a 0 ha

end TwoSquares.Poisson.GaussBounds
