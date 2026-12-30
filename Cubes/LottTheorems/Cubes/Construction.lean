import LottTheorems.Cubes.Witness
import LottTheorems.Cubes.Ramanujan
import LottTheorems.Cubes.DivisorCubicMean
import LottTheorems.Cubes.WeightVariation

/-! # The explicit polynomial and its arithmetic factor at zero
These definitions are the retained set (21) and the exponential polynomial
in Sections 4–5. The value of the rational factor at 0/1 is exactly one.
-/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace LottTheorems.Cubes
noncomputable section

def retainedDivisors (R : ℝ) : Finset ℕ :=
  (Icc 1 ⌊R^3⌋₊).filter fun d => R⁻¹ ≤ coefficient d

theorem retainedDivisors_ne_zero (R : ℝ) {d : ℕ} (hd : d ∈ retainedDivisors R) : d ≠ 0 :=
  Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp (mem_filter.mp hd).1).1)

theorem one_mem_retainedDivisors {R : ℝ} (hR : 1 ≤ R) : 1 ∈ retainedDivisors R := by
  have hpow : 1 ≤ R^3 := one_le_pow₀ hR
  have hfloor : 1 ≤ ⌊R^3⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hpow)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hfloor⟩, by simpa [coefficient] using inv_le_one_of_one_le₀ hR⟩

def cubicArithmeticWeight (R : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ retainedDivisors R, coefficient d * ramanujanProduct d n

def polynomialCoefficient (X R : ℝ) (n : ℕ) : ℝ :=
  smoothCubicWeight X n * cubicArithmeticWeight R n

def weightedCubicSum (X R θ : ℝ) : ℂ :=
  ∑ n ∈ range ⌊X⌋₊, oscillatingWeight X θ (n+1) * (cubicArithmeticWeight R (n+1) : ℂ)

theorem weightedCubicSum_re (X R θ : ℝ) :
    (weightedCubicSum X R θ).re = cubePolynomial ⌊X⌋₊ 0 (polynomialCoefficient X R) θ := by
  simp only [weightedCubicSum, Complex.re_sum, cubePolynomial, zero_add]
  apply sum_bij (fun (n : ℕ) _ => n+1)
  · intro n hn
    exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hn; omega⟩
  · intro i _ j _ h
    omega
  · intro b hb
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨b-1, mem_range.mpr (by omega), by omega⟩
  · intro n _
    rw [oscillatingWeight, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    simp only [polynomialCoefficient, Nat.cast_add, Nat.cast_one]
    ring_nf

/-- The divisor expression for S_R(a,q) used in both §3 and Lemma 4.2. -/
def rationalFactor (R : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) : ℝ :=
  ∑ d ∈ retainedDivisors R, coefficient d *
    ∑ f ∈ d.divisors, (moebius (d/f) : ℝ) * (divisorCubicMean a f).re

theorem rationalFactor_zero {R : ℝ} (hR : 1 ≤ R) : rationalFactor R (0 : ZMod 1) = 1 := by
  classical
  have hsum (d : ℕ) : (∑ f ∈ d.divisors, (moebius (d/f) : ℝ)) =
      if d = 1 then 1 else 0 := by
    have h := congrArg (fun g : ArithmeticFunction ℝ => g d) (coe_zeta_mul_coe_moebius (R := ℝ))
    simp only [coe_zeta_mul_apply, intCoe_apply, one_apply] at h
    exact (Nat.sum_div_divisors d (fun f => (moebius f : ℝ))).trans h
  have hmean (f : ℕ) : divisorCubicMean (0 : ZMod 1) f = 1 := by simp [divisorCubicMean]
  simp only [rationalFactor, hmean, Complex.one_re, mul_one, hsum, mul_ite, mul_zero]
  simpa [one_mem_retainedDivisors hR, coefficient] using
    (sum_eq_single (s := retainedDivisors R)
      (f := fun d => if d = 1 then coefficient d else 0) 1
      (fun d _ h => if_neg h) (fun h => (h (one_mem_retainedDivisors hR)).elim))

end
end LottTheorems.Cubes
