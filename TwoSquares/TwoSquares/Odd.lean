import TwoSquares.Lifting
import TwoSquares.Prime

/-! # Odd prime powers. We prove the uniform lower bound p C_(p^s) ≥ p^(-s)
without choosing the sign of a square root in a Gauss sum. -/
noncomputable section
namespace TwoSquares.Local
open Finset

theorem T_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    T p a = (p : ℂ)^2 + (p-1 : ℂ) * G p a ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hzero : G p 0 = p := by simp [G]
  have he (v : ℕ) (hv : v ∈ range p) :
      G p (a*v^2)^2 = (if v = 0 then (p : ℂ)^2 - G p a^2 else 0) + G p a^2 := by
    by_cases h : v = 0
    · simp [h, hzero]
    have hnv : ¬p ∣ v := fun hd ↦ (not_le.mpr (mem_range.mp hv)) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
    rw [G_unit_square a v (hp.coprime_iff_not_dvd.mpr hnv).symm, if_neg h, zero_add]
  rw [T, sum_congr rfl he, sum_add_distrib]
  simp [hp.pos]
  ring

theorem T_succ2 {p : ℕ} (hp : p.Prime) (a n : ℕ) :
    T (p^(n+2)) a =
      ((p : ℂ)^2*p^n - p*p^n) * G (p^(n+2)) a ^ 2 + p^5 * T (p^n) a := by
  rw [pow_add, Nat.mul_comm (p^n)]
  rw [← Nat.cast_pow (α := ℂ) p n]
  apply T_lift hp.pos (pow_pos hp.pos _)
  intro v hv
  rw [Nat.mul_comm, ← pow_add]
  exact hp.coprime_pow_of_not_dvd hv

theorem G_odd_power {p a : ℕ} (hp : p.Prime) (ho : p ≠ 2) (ha : p.Coprime a) (n : ℕ) :
    (G (p^n) a ^ 2).im = 0 ∧ ‖G (p^n) a ^ 2‖ = (p : ℝ)^n := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [pow_one] using And.intro (G_prime_real (p := p) a) (G_prime_norm ho ha)
  | more n ih _ =>
    rw [pow_add, Nat.mul_comm (p^n), G_lift_odd hp ho (pow_pos hp.pos _) ha, mul_pow]
    constructor
    · rw [← Nat.cast_pow (α := ℂ) p 2]
      simp only [Complex.mul_im, Complex.natCast_im, ih.1, mul_zero, zero_mul, add_zero]
    · rw [norm_mul, ih.2, norm_pow, Complex.norm_natCast, pow_add, mul_comm]

theorem T_odd_power {p a : ℕ} (hp : p.Prime) (ho : p ≠ 2) (ha : p.Coprime a) (n : ℕ) :
    (T (p^n) a).im = 0 ∧ ((p : ℝ)^n)^2 ≤ p * (T (p^n) a).re := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have hge (k : ℕ) : -((p : ℝ)^k) ≤ (G (p^k) a ^ 2).re := by
    rw [← (G_odd_power hp ho ha k).2]
    exact (abs_le.mp (Complex.abs_re_le_norm _)).1
  induction n using Nat.twoStepInduction with
  | zero => simpa using h1
  | one =>
    have hr := (G_odd_power hp ho ha 1).1
    have hl := hge 1
    simp only [pow_one] at hr hl ⊢
    rw [T_prime hp, ← Nat.cast_pow (α := ℂ) p 2]
    simp only [Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
      hr, mul_zero, zero_mul, add_zero, sub_zero]
    norm_num
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) * (p-1) by nlinarith)
      (show 0 ≤ (G p a^2).re + p by linarith)]
  | more n ih _ =>
    have hr := (G_odd_power hp ho ha (n+2)).1
    have hl := hge (n+2)
    rw [T_succ2 hp]
    have hs : (p : ℂ)^2*p^n - p*p^n = (((p : ℝ)^2*p^n - p*p^n : ℝ) : ℂ) := by push_cast; rfl
    have ht : (p : ℂ)^5 = (((p : ℝ)^5 : ℝ) : ℂ) := by push_cast; rfl
    rw [hs, ht]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hr, ih.1, mul_zero, zero_mul, add_zero, sub_zero,
      true_and]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hc : 0 ≤ (p : ℝ) * (p^2*p^n - p*p^n) :=
      mul_nonneg hp0 (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (by nlinarith) (by positivity)))
    have hmul := mul_le_mul_of_nonneg_left hl hc
    have hlow := mul_le_mul_of_nonneg_left ih.2 (by positivity : 0 ≤ (p : ℝ)^5)
    rw [pow_add (p : ℝ)] at hmul ⊢
    linarith

end TwoSquares.Local
