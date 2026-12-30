import TwoSquares.Sector
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The Archimedean sector in Section 5 and the sign of the major term -/
noncomputable section
namespace TwoSquares
open MeasureTheory

/-- The sector assertion only needs continuity, nonnegativity and support. -/
structure Profile where
  U : ℝ → ℝ
  cont : Continuous U
  nonneg : ∀ x, 0 ≤ U x
  support : ∀ x, U x ≠ 0 → x ∈ Set.Icc 1 2
  positive : ∃ t, 0 < U t

def base (t : ℝ) (x : ℝ × ℝ) : ℂ :=
  1 - ((2 * Real.pi * t * (x.1^2 + x.2^2) : ℝ) : ℂ) * Complex.I

@[simp] theorem base_re (t : ℝ) (x : ℝ × ℝ) : (base t x).re = 1 := by
  simp only [base, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]

/-- Direct principal-power proof. The real part is positive by the
argument bound, and the square has positive real part as well. -/
theorem invRoot_sector {z : ℂ} (hz : 0 < z.re) :
    |(z ^ (-1/2 : ℂ)).im| < (z ^ (-1/2 : ℂ)).re := by
  have hn : z ≠ 0 := fun h ↦ by simp [h] at hz
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hp : 0 < (z ^ (-1/2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hn, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    simp only [Set.mem_Ioo, Complex.mul_im, Complex.log_im]
    norm_num
    constructor <;> linarith [Real.pi_pos]
  have hs : 0 < ((z ^ (-1/2 : ℂ))^2).re := by
    rw [← Complex.cpow_mul_nat, show (-1/2 : ℂ) * ↑(2 : ℕ) = -1 by norm_num,
      Complex.cpow_neg_one, Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr hn)
  rw [sq, Complex.mul_re] at hs
  apply abs_lt.mpr
  constructor <;> nlinarith

namespace Profile
variable (u : Profile)

def integrand (t : ℝ) (x : ℝ × ℝ) : ℂ :=
  ((u.U x.1 * u.U x.2 : ℝ) : ℂ) * (base t x) ^ (-1/2 : ℂ)

def W (t : ℝ) : ℂ :=
  (∫ x : ℝ × ℝ, u.integrand t x) / (((∫ x, u.U x)^2 : ℝ) : ℂ)

theorem integrand_integrable (t : ℝ) : Integrable (u.integrand t) := by
  have hpow : Continuous (fun x ↦ base t x ^ (-1/2 : ℂ)) :=
    Continuous.cpow (by unfold base; fun_prop) continuous_const (fun x ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
  have hu := u.cont
  have hc : Continuous (u.integrand t) := by unfold integrand; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((isCompact_Icc (a := (1 : ℝ)) (b := 2)).prod
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)))
  intro x hx
  by_cases hx₁ : u.U x.1 = 0
  · simp [integrand, hx₁]
  · have hx₂ : u.U x.2 = 0 := by
      by_contra h
      exact hx ⟨u.support x.1 hx₁, u.support x.2 h⟩
    simp [integrand, hx₂]

theorem integrand_sector (t : ℝ) (x : ℝ × ℝ) :
    |(u.integrand t x).im| ≤ (u.integrand t x).re := by
  have hw := mul_nonneg (u.nonneg x.1) (u.nonneg x.2)
  rw [integrand, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (invRoot_sector (by simp)).le hw

theorem W_sector (t : ℝ) : |(u.W t).im| ≤ (u.W t).re := by
  have hi := u.integrand_integrable t
  have he : |(∫ x : ℝ × ℝ, u.integrand t x).im| ≤ (∫ x : ℝ × ℝ, u.integrand t x).re := by
    change |RCLike.im (∫ x : ℝ × ℝ, u.integrand t x)| ≤
      RCLike.re (∫ x : ℝ × ℝ, u.integrand t x)
    rw [← integral_im hi, ← integral_re hi]
    exact abs_integral_le_integral_abs.trans (integral_mono hi.im.abs hi.re (u.integrand_sector t))
  rw [W, Complex.div_ofReal_re, Complex.div_ofReal_im, abs_div, abs_of_nonneg (sq_nonneg (∫ x, u.U x))]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

/-- Both factors here are given by their actual finite sum and integral. -/
theorem major_term_nonneg {q a : ℕ} (hq : 0 < q) (ha : q.Coprime a) (t : ℝ) :
    0 ≤ (Local.C q a * u.W t).re :=
  Local.main_nonneg hq ha (u.W_sector t)

end Profile
end TwoSquares
