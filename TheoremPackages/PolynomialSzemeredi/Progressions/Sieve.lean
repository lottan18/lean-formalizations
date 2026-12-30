import Progressions.Transfer
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The Selberg weight in §4 of the generalized twin paper, also used coordinatewise
in the prime lattice paper. The divisor sum is squared before multiplying factors. -/
open Finset Real
noncomputable section
namespace Progressions
open Twins

def mollified (χ : ℝ → ℝ) (R : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * χ (log d / log R)

def scale (W : ℕ) (R : ℝ) : ℝ := W.totient * log R / W

def localWeight (χ : ℝ → ℝ) (W : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  scale W R * mollified χ R n ^ 2

def amplitude (W N : ℕ) (η : ℝ) (k : ℕ) : ℝ := (η/10 * scale W N)^k

structure Cutoff (χ : ℝ → ℝ) : Prop where
  at_zero : 1/2 ≤ χ 0
  support : ∀ t, 1 < t → χ t = 0

variable {χ : ℝ → ℝ} {W N n : ℕ} {R η : ℝ}

theorem Rough.of_dvd {m : ℕ} (h : Rough n R) (hm : m ∣ n) : Rough m R :=
  fun p hp hpm => h p hp (hpm.trans hm)

theorem Rough.divisor_gt (h : Rough n R) {d : ℕ} (hd : d ∈ n.divisors)
    (hd1 : d ≠ 1) : R < d := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
  exact (h p hp (hpd.trans (Nat.mem_divisors.mp hd).1)).trans_le
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hpd))

theorem only_one (hχ : Cutoff χ) (hr : 1 < R) (hn : 0 < n) (h : Rough n R) :
    mollified χ R n = χ 0 := by
  unfold mollified
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩)]
  · simp
  intro d hd hd1
  have hdR := Rough.divisor_gt h hd hd1
  have ht : 1 < log d / log R := by
    rw [lt_div_iff₀ (log_pos hr),one_mul]
    exact log_lt_log (zero_lt_one.trans hr) hdR
  rw [hχ.support _ ht,mul_zero]

theorem scale_pos (hw : 0 < W) (hr : 1 < R) : 0 < scale W R :=
  div_pos (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hw) (log_pos hr))
    (by exact_mod_cast hw)

theorem amplitude_pos (hw : 0 < W) (hn : 1 < N) (he : 0 < η) (k : ℕ) :
    0 < amplitude W N η k :=
  pow_pos (mul_pos (by positivity) (scale_pos hw (by exact_mod_cast hn))) _

theorem local_nonneg (χ : ℝ → ℝ) (hw : 0 < W) (hr : 1 < R) (n : ℕ) :
    0 ≤ localWeight χ W R n := mul_nonneg (scale_pos hw hr).le (sq_nonneg _)

theorem local_lower (hχ : Cutoff χ) (hw : 0 < W) (hN : 1 < N) (he : 0 < η)
    (hn : 0 < n) (h : Rough n ((N:ℝ)^η)) :
    η/10 * scale W N ≤ localWeight χ W ((N:ℝ)^η) n := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hr := one_lt_rpow hN' he
  have hs : scale W ((N:ℝ)^η) = η * scale W N := by
    unfold scale
    rw [log_rpow (zero_lt_one.trans hN')]
    ring
  unfold localWeight
  rw [only_one hχ hr hn h,hs]
  have ht : (1:ℝ)/10 ≤ (χ 0)^2 := by nlinarith [hχ.at_zero]
  rw [show η/10 * scale W ↑N = η * scale W ↑N * (1/10) by ring]
  exact mul_le_mul_of_nonneg_left ht (mul_pos he (scale_pos hw hN')).le

theorem rough_interior {ε : ℝ} (he : 0 < ε) (hη : η < ε/2)
    (hN : 1 < N) (hn : N ≤ n^2) : (N:ℝ)^η < (n:ℝ)^ε := by
  have h : (1:ℝ) < N := by exact_mod_cast hN
  calc
    _ < (N:ℝ)^(ε/2) := rpow_lt_rpow_of_exponent_lt h hη
    _ ≤ ((n:ℝ)^2)^(ε/2) := rpow_le_rpow (by positivity)
      (by exact_mod_cast hn) (by positivity)
    _ = _ := by
      rw [← rpow_natCast_mul (by positivity : (0:ℝ) ≤ n)]
      norm_num
      ring_nf

end Progressions
