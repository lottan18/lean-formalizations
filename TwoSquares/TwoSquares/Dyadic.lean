import TwoSquares.Odd

/-! # The dyadic sector, including the exact real part and the strict margin -/
noncomputable section
namespace TwoSquares.Local
open Finset

theorem ψ_two {a : ℕ} (ha : Nat.Coprime 2 a) : ψ 2 a = -1 := by
  obtain ⟨k, hk⟩ := Nat.coprime_two_left.mp ha
  rw [hk, Nat.add_comm, ψ_periodic (by decide)]
  rw [ψ, show 2 * (Real.pi : ℂ) * Complex.I * (↑(1 : ℕ) : ℂ) / ↑(2 : ℕ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

theorem ψ_four_sq {a : ℕ} (ha : Nat.Coprime 2 a) : ψ 4 a ^ 2 = -1 := by
  rw [sq, ← ψ_add, ← two_mul]
  exact (ψ_scale (q := 2) (by decide : 0 < 2) a).trans (ψ_two ha)

theorem ψ_four_pm {a : ℕ} (ha : Nat.Coprime 2 a) : ψ 4 a = Complex.I ∨ ψ 4 a = -Complex.I :=
  eq_or_eq_neg_of_sq_eq_sq _ _ ((ψ_four_sq ha).trans Complex.I_sq.symm)

theorem G_two {a : ℕ} (ha : Nat.Coprime 2 a) : G 2 a = 0 := by
  simp [G, sum_range_succ, ψ_two ha]

private theorem phase_small {q : ℕ} (hq : 0 < q) (a b r : ℕ) (h : b % q = r) :
    ψ q (a*b) = ψ q (a*r) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ψ_char, ψ_char, Nat.cast_mul, Nat.cast_mul, ← h, ZMod.natCast_mod]

theorem G_four_sq {a : ℕ} (ha : Nat.Coprime 2 a) : G 4 a ^ 2 = 8 * ψ 4 a := by
  have h4 := phase_small (by decide : 0 < 4) a 4 0 (by decide)
  have h9 := phase_small (by decide : 0 < 4) a 9 1 (by decide)
  have he : G 4 a = 2 + 2 * ψ 4 a := by
    norm_num [G, sum_range_succ, h4, h9]
    ring
  rw [he]
  linear_combination 4 * ψ_four_sq ha

theorem G_eight_sq {a : ℕ} (ha : Nat.Coprime 2 a) : G 8 a ^ 2 = 16 * ψ 4 a := by
  have h4 : ψ 8 (a*4) = -1 := by
    rw [Nat.mul_comm]
    exact (ψ_scale (q := 2) (by decide : 0 < 4) a).trans (ψ_two ha)
  have h9 := phase_small (by decide : 0 < 8) a 9 1 (by decide)
  have h16 := phase_small (by decide : 0 < 8) a 16 0 (by decide)
  have h25 := phase_small (by decide : 0 < 8) a 25 1 (by decide)
  have h36 := phase_small (by decide : 0 < 8) a 36 4 (by decide)
  have h49 := phase_small (by decide : 0 < 8) a 49 1 (by decide)
  have he : G 8 a = 4 * ψ 8 a := by
    norm_num [G, sum_range_succ, h4, h9, h16, h25, h36, h49]
    ring
  rw [he, mul_pow, sq (ψ 8 a), ← ψ_add, ← two_mul]
  have h := ψ_scale (q := 4) (by decide : 0 < 2) a
  change ψ 8 (2*a) = ψ 4 a at h
  rw [h]
  norm_num

theorem G_dyadic {a : ℕ} (ha : Nat.Coprime 2 a) (n : ℕ) :
    G (2^(n+2)) a ^ 2 = 8 * (2 : ℂ)^n * ψ 4 a := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using G_four_sq ha
  | one => norm_num; exact G_eight_sq ha
  | more n ih _ =>
    have hr : G (2^(n+2+2)) a = 2 * G (2^(n+2)) a := by
      rw [show 2^(n+2+2) = 2^2*(4*2^n) by ring, show 2^(n+2) = 4*2^n by ring]
      exact G_lift_two (by positivity) ha
    rw [hr, mul_pow, ih, pow_add]
    ring

theorem T_dyadic {a : ℕ} (ha : Nat.Coprime 2 a) (n : ℕ) :
    (T (2^n) a).re = ((2 : ℝ)^n)^2 * 2^(n/2) ∧
    |(T (2^n) a).im| ≤ (T (2^n) a).re - ((2 : ℝ)^n)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pow_one, T_prime Nat.prime_two, G_two ha]
    norm_num [sq, Complex.mul_re, Complex.mul_im]
  | more n ih _ =>
    have ht : T (2^(n+2)) a = (((16 * ((2:ℝ)^n)^2 : ℝ)) : ℂ) * ψ 4 a +
        (32 : ℂ) * T (2^n) a := by
      rw [T_succ2 Nat.prime_two, G_dyadic ha]
      push_cast
      ring
    have hr : (ψ 4 a).re = 0 := by rcases ψ_four_pm ha with h|h <;> simp [h]
    have hi : |(ψ 4 a).im| = 1 := by rcases ψ_four_pm ha with h|h <;> simp [h]
    rw [ht]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hr,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    norm_num [
      show (n+2)/2 = n/2+1 by omega, pow_add]
    constructor
    · rw [ih.1]
      ring
    · apply (abs_add_le _ _).trans
      rw [abs_mul (16 * _ : ℝ), abs_mul (32 : ℝ), hi, abs_of_nonneg (by positivity : (0:ℝ) ≤ 16*(2^n)^2),
        abs_of_pos (by norm_num : (0:ℝ) < 32)]
      linarith [ih.2]

end TwoSquares.Local
