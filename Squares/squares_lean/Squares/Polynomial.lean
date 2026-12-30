import Squares.Witness
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Elementary integral facts about the actual cosine polynomials. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Squares

theorem continuous_squarePolynomial (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    Continuous (squarePolynomial X a₀ a) := by
  unfold squarePolynomial
  fun_prop

theorem integral_cos_integer_frequency (k : ℤ) (hk : k ≠ 0) :
    (∫ θ : ℝ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * θ)) = 0 := by
  have hc : 2 * Real.pi * (k : ℝ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by exact_mod_cast hk)
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc]
  simp only [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul]
  have heq : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [heq, Real.sin_int_mul_pi, mul_zero]

theorem integral_cos_square_frequency (n : ℕ) (hn : 0 < n) :
    (∫ θ : ℝ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)) = 0 := by
  have h := integral_cos_integer_frequency ((n : ℤ)^2) (pow_ne_zero _ (by exact_mod_cast hn.ne'))
  simpa using h

/-- Orthogonality identifies the constant coefficient with the integral. -/
theorem integral_squarePolynomial (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..1, squarePolynomial X a₀ a θ) = a₀ := by
  have hterm : ∀ n : ℕ, IntervalIntegrable
      (fun θ : ℝ => a n * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)) volume 0 1 := by
    intro n
    apply Continuous.intervalIntegrable
    fun_prop
  have hsumInt : IntervalIntegrable (fun θ : ℝ =>
      ∑ n ∈ Finset.Icc 1 X, a n * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  unfold squarePolynomial
  rw [intervalIntegral.integral_add intervalIntegrable_const hsumInt]
  rw [intervalIntegral.integral_finset_sum (fun n _ => hterm n)]
  have hsum : (∑ n ∈ Finset.Icc 1 X,
      ∫ θ : ℝ in (0 : ℝ)..1, a n * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [intervalIntegral.integral_const_mul,
      integral_cos_square_frequency n (by have := (Finset.mem_Icc.mp hn).1; omega), mul_zero]
  rw [hsum]
  simp

theorem witness_constant_nonneg {X : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (h : IsSquareWitness X a₀ a) : 0 ≤ a₀ := by
  rw [← integral_squarePolynomial X a₀ a]
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num) h.1

/-- Normalization rules out a zero integral for the nonnegative continuous
polynomial; this establishes the strict positivity used in Appendix B. -/
theorem witness_constant_pos {X : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (h : IsSquareWitness X a₀ a) : 0 < a₀ := by
  have hp := continuous_squarePolynomial X a₀ a
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ : ℝ => (0 : ℝ)) (g := squarePolynomial X a₀ a)
    (by norm_num : (0 : ℝ) < 1) continuous_const.continuousOn hp.continuousOn
    (fun θ _ => h.1 θ)
    ⟨0, by norm_num, by rw [h.2]; norm_num⟩
  simpa only [intervalIntegral.integral_zero, integral_squarePolynomial] using hi

/-- Orthogonality, including the zero frequency. -/
theorem integral_cos_integer_frequency_eq (k : ℤ) :
    (∫ θ : ℝ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · rw [if_neg hk, integral_cos_integer_frequency k hk]

theorem integral_two_cos_mul_cos (k l : ℤ) :
    (∫ θ : ℝ in (0 : ℝ)..1,
      2 * Real.cos (2 * Real.pi * (k : ℝ) * θ) *
        Real.cos (2 * Real.pi * (l : ℝ) * θ)) =
      (if k - l = 0 then 1 else 0) + (if k + l = 0 then 1 else 0) := by
  have heq : (fun θ : ℝ =>
      2 * Real.cos (2 * Real.pi * (k : ℝ) * θ) *
        Real.cos (2 * Real.pi * (l : ℝ) * θ)) =
      (fun θ : ℝ => Real.cos (2 * Real.pi * ((k-l : ℤ) : ℝ) * θ) +
        Real.cos (2 * Real.pi * ((k+l : ℤ) : ℝ) * θ)) := by
    funext θ
    rw [Real.two_mul_cos_mul_cos]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [heq, intervalIntegral.integral_add]
  · rw [integral_cos_integer_frequency_eq, integral_cos_integer_frequency_eq]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem integral_two_square_cos_mul (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∫ θ : ℝ in (0 : ℝ)..1,
      2 * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ) *
        Real.cos (2 * Real.pi * (m : ℝ)^2 * θ)) =
      if n = m then 1 else 0 := by
  have h := integral_two_cos_mul_cos ((n : ℤ)^2) ((m : ℤ)^2)
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hsum : (n : ℤ)^2 + (m : ℤ)^2 ≠ 0 := by positivity
  have heq : ((n : ℤ)^2 - (m : ℤ)^2 = 0) ↔ n = m := by
    constructor
    · intro hnm
      have : (n : ℤ) = m := by nlinarith
      exact_mod_cast this
    · intro hnm
      subst m
      ring
  simpa only [Int.cast_pow, Int.cast_natCast, if_neg hsum, heq, add_zero] using h

/-- Exact extraction of a nonconstant coefficient by cosine orthogonality. -/
theorem integral_extract_coefficient (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ)
    (n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
    (∫ θ : ℝ in (0 : ℝ)..1,
      2 * squarePolynomial X a₀ a θ * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)) = a n := by
  have hnpos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hexpand : (fun θ : ℝ => 2 * squarePolynomial X a₀ a θ *
      Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)) =
      (fun θ : ℝ => (2 * a₀) * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ) +
        ∑ m ∈ Finset.Icc 1 X, a m *
          (2 * Real.cos (2 * Real.pi * (m : ℝ)^2 * θ) *
            Real.cos (2 * Real.pi * (n : ℝ)^2 * θ))) := by
    funext θ
    simp only [squarePolynomial, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hexpand, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, integral_cos_square_frequency n hnpos,
      mul_zero, zero_add, intervalIntegral.integral_finset_sum]
    · calc
        _ = ∑ m ∈ Finset.Icc 1 X, if m = n then a m else 0 := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [intervalIntegral.integral_const_mul,
            integral_two_square_cos_mul m n (by have := (Finset.mem_Icc.mp hm).1; omega) hnpos]
          split_ifs <;> simp
        _ = a n := by simp [hn]
    · intro m hm
      apply Continuous.intervalIntegrable
      fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop

/-- The coefficient bound used in the lower-bound appendix, proved for actual
cosine polynomials rather than assumed as a Fourier-analysis interface. -/
theorem witness_coefficient_bound {X : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (h : IsSquareWitness X a₀ a) {n : ℕ} (hn : n ∈ Finset.Icc 1 X) :
    |a n| ≤ 2 * a₀ := by
  have hp := continuous_squarePolynomial X a₀ a
  have hi : IntervalIntegrable (fun θ : ℝ =>
      2 * squarePolynomial X a₀ a θ * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi₂ : IntervalIntegrable (fun θ : ℝ => 2 * squarePolynomial X a₀ a θ) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi₃ : IntervalIntegrable (fun θ : ℝ => -(2 * squarePolynomial X a₀ a θ)) volume 0 1 := hi₂.neg
  apply abs_le.mpr
  constructor
  · have hb := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 1) hi₃ hi
      (fun θ => by
        have hpθ := h.1 θ
        have hc := Real.neg_one_le_cos (2 * Real.pi * (n : ℝ)^2 * θ)
        nlinarith)
    simpa only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      integral_squarePolynomial, integral_extract_coefficient X a₀ a n hn] using hb
  · have hb := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 1) hi hi₂
      (fun θ => by
        have hpθ := h.1 θ
        have hc := Real.cos_le_one (2 * Real.pi * (n : ℝ)^2 * θ)
        nlinarith)
    simpa only [intervalIntegral.integral_const_mul,
      integral_squarePolynomial, integral_extract_coefficient X a₀ a n hn] using hb

end Squares
