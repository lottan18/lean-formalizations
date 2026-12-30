/- Ported from the authors’ single-squares archive for Lean 4.33.1. See UPSTREAM.md. -/
import TwoSquares.Poisson.Gaussian
import TwoSquares.Poisson.ResidueDecomposition

/-!
# Poisson expansion of an actual quadratic Gaussian sum

All summability conditions are proved from Gaussian decay. The rational phase
is the standard character on `ZMod q`; the complete sums are the actual finite
quadratic Gauss sums from `GaussAlgebra`.
-/

open scoped BigOperators FourierTransform
open Finset

namespace TwoSquares.Poisson.GaussianExpansion

open TwoSquares.Poisson.Gaussian TwoSquares.Poisson.GaussAlgebra TwoSquares.Poisson.ResidueDecomposition

variable {q : ℕ} [NeZero q]

lemma real_integer_gaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ)^2)) := by
  have h := (nonzero_gaussian_summable ha).update 0 1
  convert! h using 1
  funext n
  by_cases hn : n = 0 <;> simp [hn]

lemma integer_gaussian_summable {b : ℂ} (hb : 0 < b.re) :
    Summable (fun n : ℤ => Complex.exp (-b * (n : ℂ)^2)) := by
  apply Summable.of_norm
  have hnorm (n : ℤ) : ‖Complex.exp (-b * (n : ℂ)^2)‖ =
      Real.exp (-b.re * (n : ℝ)^2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_intCast, ← Complex.ofReal_pow, Complex.mul_re]
  simp_rw [hnorm]
  exact real_integer_gaussian_summable hb

lemma fourier_sample_summable {b : ℂ} (hb : 0 < b.re) {Q : ℝ} (hQ : 0 < Q) :
    Summable (fun l : ℤ =>
      (𝓕 (fun x : ℝ => Complex.exp (-b * (x : ℂ)^2))) ((l : ℝ)/Q)) := by
  apply Summable.of_norm
  have h := (real_integer_gaussian_summable (fourierDecay_pos hb hQ)).mul_left
    (Real.sqrt (Real.pi / ‖b‖))
  convert! h using 1
  funext l
  rw [gaussian_fourier_norm hb]
  congr 2
  unfold fourierDecay
  ring

lemma character_linear_formula (r : ZMod q) (l : ℤ) :
    ZMod.stdAddChar ((l : ZMod q)*r) =
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r.val : ℂ) / (q : ℂ)) := by
  have he : (l : ZMod q)*r = ((l*(r.val : ℤ) : ℤ) : ZMod q) := by simp
  rw [he, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The residue progression formula in the character notation used by the
complete quadratic sums. -/
theorem residue_poisson_character {b : ℂ} (hb : 0 < b.re) (r : ZMod q) :
    (∑' k : ℤ, Complex.exp (-b * (((q : ℤ)*k + r.val : ℤ) : ℂ)^2)) =
      ∑' l : ℤ, ZMod.stdAddChar ((l : ZMod q)*r) *
        ((𝓕 (fun x : ℝ => Complex.exp (-b * (x : ℂ)^2))) ((l : ℝ)/q) / (q : ℂ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h := gaussian_residue_poisson hb hq (r.val : ℝ)
  convert! h using 1
  · congr 1
    funext k
    congr 1
    push_cast
    rfl
  · apply tsum_congr
    intro l
    rw [character_linear_formula, gaussian_fourier hb, gaussian_amplitude_scale hb hq]
    push_cast
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    have hexp : -Real.pi^2 * ((l : ℂ)/(q : ℂ))^2 / b =
        -Real.pi^2 * (l : ℂ)^2 / (b*(q : ℂ)^2) := by ring
    rw [hexp]
    ring

lemma gauss_times_summable (a : ZMod q) (A : ℤ → ℂ) (hA : Summable A) :
    Summable (fun l : ℤ => quadraticLinearSum a (l : ZMod q) * A l) := by
  apply Summable.of_norm_bounded (hA.norm.mul_left (q : ℝ))
  intro l
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (quadraticLinearSum_norm_le _ _) (norm_nonneg _)

/-- Exact Poisson expansion, including all nonzero frequencies. -/
theorem quadratic_gaussian_poisson (a : ZMod q) {b : ℂ} (hb : 0 < b.re) :
    (∑' n : ℤ, ZMod.stdAddChar (a*(n : ZMod q)^2) * Complex.exp (-b*(n : ℂ)^2)) =
      ∑' l : ℤ, (quadraticLinearSum a (l : ZMod q) / (q : ℂ)) *
        (𝓕 (fun x : ℝ => Complex.exp (-b*(x : ℂ)^2))) ((l : ℝ)/q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [quadratic_residue_tsum a _ (integer_gaussian_summable hb)]
  simp_rw [residue_poisson_character hb]
  rw [fourier_residue_exchange a _ ((fourier_sample_summable hb hq).div_const (q : ℂ))]
  apply tsum_congr
  intro l
  ring

/-- Separating the zero frequency exposes the precise main term. -/
theorem quadratic_gaussian_main_and_remainder (a : ZMod q) {b : ℂ} (hb : 0 < b.re) :
    (∑' n : ℤ, ZMod.stdAddChar (a*(n : ZMod q)^2) * Complex.exp (-b*(n : ℂ)^2)) =
      (quadraticSum a / (q : ℂ)) * (Real.pi / b : ℂ)^(1/2 : ℂ) +
        ∑' l : ℤ, if l = 0 then 0 else
          (quadraticLinearSum a (l : ZMod q) / (q : ℂ)) *
            (𝓕 (fun x : ℝ => Complex.exp (-b*(x : ℂ)^2))) ((l : ℝ)/q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs := gauss_times_summable a _ ((fourier_sample_summable hb hq).div_const (q : ℂ))
  have hs' : Summable (fun l : ℤ => (quadraticLinearSum a (l : ZMod q) / (q : ℂ)) *
      (𝓕 (fun x : ℝ => Complex.exp (-b*(x : ℂ)^2))) ((l : ℝ)/q)) := by
    convert hs using 1
    funext l
    ring
  rw [quadratic_gaussian_poisson a hb, hs'.tsum_eq_add_tsum_ite 0]
  congr 1
  simp only [Int.cast_zero, zero_div, quadraticLinearSum_zero_linear]
  rw [gaussian_fourier hb]
  simp

/-- A quantitative approximation for an actual primitive quadratic Gaussian
sum, with no hypothesis asserting its Poisson expansion. -/
theorem primitive_gaussian_approximation (a : ZMod q) (ha : IsUnit a)
    {b : ℂ} (hb : 0 < b.re) :
    ‖(∑' n : ℤ, ZMod.stdAddChar (a*(n : ZMod q)^2) * Complex.exp (-b*(n : ℂ)^2)) -
      (quadraticSum a / (q : ℂ)) * (Real.pi / b : ℂ)^(1/2 : ℂ)‖ ≤
        Real.sqrt (2 * (q : ℝ)) * Real.sqrt (‖b‖ / b.re) := by
  rw [quadratic_gaussian_main_and_remainder a hb, add_sub_cancel_left]
  exact primitive_poisson_remainder_bound a ha hb

end TwoSquares.Poisson.GaussianExpansion
