import TwoSquares.Minor
import TwoSquares.Poisson.GaussianExpansion

/-! # One-dimensional Poisson summation in the dilation variable -/
noncomputable section
namespace TwoSquares.MajorArc
open Finset Real CircleMethod Local Poisson.Gaussian Poisson.GaussianExpansion

theorem rational_phase (r : ℚ) (n : ℕ) :
    ψ r.den (numerator r * n) = stdExp (r * (n : ℝ)) := by
  have : NeZero r.den := ⟨r.den_nz⟩
  rw [ψ_char, Nat.cast_mul, numerator, ZMod.natCast_zmod_val,
    show (r.num : ZMod r.den) * n = ((r.num*(n:ℤ) : ℤ) : ZMod r.den) by simp,
    ZMod.stdAddChar_coe, stdExp]
  congr 1
  push_cast
  rw [Rat.cast_def]
  ring

def arith (r : ℚ) (m : ℕ) := G r.den (numerator r * m) / (r.den : ℂ)

theorem arith_reduce (r : ℚ) (m : ℕ) :
    arith r m = G (r*m).den (numerator (r*m)) / ((r*m).den : ℂ) := by
  let s := r * m
  have hd : s.den ∣ r.den := by simpa [s] using Rat.mul_den_dvd r (m : ℚ)
  obtain ⟨k, hk⟩ := hd
  have hkg : (k : ℂ) ≠ 0 := by
    have hn : k ≠ 0 := by intro hh; exact r.den_nz (by rw [hk, hh, mul_zero])
    exact_mod_cast hn
  have he (x : ℕ) : ψ r.den (numerator r * m * x^2) =
      ψ s.den (numerator s * x^2) := by
    rw [mul_assoc, rational_phase, rational_phase]
    unfold s
    push_cast
    ring_nf
  have he' : G r.den (numerator r * m) = k * G s.den (numerator s) := by
    unfold G
    simp_rw [he]
    rw [hk]
    apply sum_blocks
    intro x y
    rw [show numerator s * (x+s.den*y)^2 =
      numerator s*x^2 + s.den*(2*numerator s*x*y + numerator s*s.den*y^2) by ring,
      ψ_periodic s.pos]
  rw [arith, he', hk, Nat.cast_mul, mul_comm (s.den:ℂ), mul_div_mul_left _ _ hkg]

theorem kernel_tsum {H : ℝ} (hh : 0 < H) (θ : ℝ) (p : ℕ × ℕ) :
    (∑' n : ℤ, kernel H (θ*normForm p) n).re = 2 * series H p θ := by
  let f (n : ℤ) := kernel H (θ*normForm p) n
  have hs : Summable f := by
    unfold f
    simp_rw [kernel_eq]
    simpa only [Complex.ofReal_intCast] using integer_gaussian_summable
      (coefficient_re_pos hh (θ*normForm p))
  have hn : Summable (fun n : ℕ ↦ f n) := hs.comp_injective (Nat.cast_injective : Function.Injective ((↑) : ℕ → ℤ))
  have he (n : ℕ) : f (- (n : ℤ)) = f n := by simp [f, kernel]
  have hg : Summable (fun n : ℕ ↦ f (- (n : ℤ))) := by
    simp_rw [he]
    exact hn
  change (∑' n : ℤ, f n).re = _
  rw [hn.tsum_of_nat_of_neg hg]
  simp_rw [he]
  have hreal (n : ℕ) : (f ((n+1 : ℕ) : ℤ)).re =
      gauss H (n+1) * cosine (freq p (n+1)) θ := by
    unfold f kernel
    rw [Complex.re_ofReal_mul, gauss, if_neg (Nat.succ_ne_zero n), cosine, freq]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ↑(θ*normForm p : ℝ) *
        (↑(↑(↑(n+1 : ℕ) : ℤ) : ℝ) : ℂ)^2 =
        (↑(2 * π * ((↑((n+1)^2 * normForm p : ℕ) : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re, neg_div, Int.cast_natCast]
  have hn' : Summable (fun n : ℕ ↦ f ((n+1:ℕ):ℤ)) := (summable_nat_add_iff 1).mpr hn
  rw [hn.tsum_eq_zero_add, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.re_tsum hn',
    series, (cosine_summable hh (freq p) θ).tsum_eq_zero_add]
  simp_rw [hreal]
  have hf : f 0 = 1 := by simp [f, kernel]
  rw [Nat.cast_zero, hf, Complex.one_re, show gauss H 0 = 1/2 by simp [gauss],
    show freq p 0 = 0 by simp [freq], show cosine 0 θ = 1 by simp [cosine]]
  ring

theorem kernel_factor (r : ℚ) (t H : ℝ) (n : ℤ) :
    letI : NeZero r.den := ⟨r.den_nz⟩
    kernel H (t+r) n = ZMod.stdAddChar ((numerator r : ZMod r.den) * (n : ZMod r.den)^2) *
      Complex.exp (-coefficient H t * (n : ℂ)^2) := by
  have : NeZero r.den := ⟨r.den_nz⟩
  rw [kernel_eq, numerator, ZMod.natCast_zmod_val,
    show (r.num : ZMod r.den) * (n : ZMod r.den)^2 = ((r.num*n^2 : ℤ) : ZMod r.den) by simp,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  unfold coefficient
  push_cast
  rw [Rat.cast_def]
  ring

def poissonConstant := √(2 * (1 + 16*π))

theorem series_approx {H θ : ℝ} (hh : 0 < H) {r : ℚ} (hd : (r.den:ℝ) ≤ H)
    (hb : |θ-r| ≤ 1 / ((r.den:ℝ)*H^3)) (p : ℕ × ℕ)
    (hm : (normForm p : ℝ) ≤ 8*H^2) :
    |2 * series H p θ - (arith r (normForm p) *
      oscillatoryIntegral H ((θ-r) * normForm p)).re| ≤ poissonConstant * √H := by
  let s := r * (normForm p : ℚ)
  let η := (θ-r) * (normForm p:ℝ)
  have : NeZero s.den := ⟨s.den_nz⟩
  have hq0 : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hd0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hd' : (s.den:ℝ) ≤ r.den := by
    have hs : s.den ∣ r.den := by simpa [s] using Rat.mul_den_dvd r (normForm p : ℚ)
    exact_mod_cast Nat.le_of_dvd r.pos hs
  have ha := (ZMod.isUnit_iff_coprime _ _).mpr (numerator_coprime s).symm
  have hp := primitive_gaussian_approximation (numerator s : ZMod s.den) ha (coefficient_re_pos hh η)
  have hθ : θ * normForm p = η + s := by unfold η s; push_cast; ring
  rw [← kernel_tsum hh, hθ, arith_reduce, integral_formula hh]
  simp_rw [kernel_factor s η H]
  rw [G_char (q := s.den)]
  apply (Complex.abs_re_le_norm (_ - _)).trans
  apply hp.trans
  have he : |η| ≤ 8 / ((s.den:ℝ) * H) := by
    unfold η
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (normForm p) : 0 ≤ (normForm p:ℝ))]
    calc
      _ ≤ (1 / ((r.den : ℝ)*H^3)) * (8*H^2) := by gcongr
      _ = 8 / ((r.den:ℝ) * H) := by field_simp
      _ ≤ _ := by gcongr
  have hratio : (s.den : ℝ) * (‖coefficient H η‖ / (coefficient H η).re)
      ≤ (1 + 16*π)*H := by
    apply (mul_le_mul_of_nonneg_left (coefficient_ratio_le hh η) hq0.le).trans
    have hx := (le_div_iff₀ (by positivity : 0 < (s.den:ℝ)*H)).mp he
    linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*π*H)]
  unfold poissonConstant
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  linarith

end TwoSquares.MajorArc
