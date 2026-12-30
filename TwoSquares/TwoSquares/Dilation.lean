import TwoSquares.DilationDecay
import TwoSquares.Plane
import TwoSquares.MajorMean

noncomputable section
namespace TwoSquares.Paper
open Real Finset Local MajorArc Poisson.Gaussian Poisson.GaussianExpansion Poisson.GaussAlgebra

def dilationCost (n : ℕ) := (n.factorial : ℝ) * 16^(2*n) * budget (2*n)

theorem dilationCost_nonneg (n : ℕ) : 0 ≤ dilationCost n :=
  mul_nonneg (by positivity) (budget_nonneg _)

theorem radius_le {H : ℝ} (hh : 0 < H) (β : ℝ) {m : ℕ}
    (hm : (m:ℝ) ≤ 8*H^2) (q : ℕ) :
    radius H (β*m) q ≤ 16 * step q H (β*H^4) := by
  unfold radius step
  apply (mul_le_mul_of_nonneg_left (coefficient_ratio_le hh (β*m))
    (by positivity : 0 ≤ (q:ℝ)/(π*H))).trans
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ H^4)]
  calc
    _ ≤ ((q:ℝ)/(π*H)) * (1+2*π*(|β| *(8*H^2))*H^2) := by gcongr
    _ ≤ _ := by
      have hpi := Real.pi_pos
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

theorem kernel_split (r : ℚ) (m : ℕ) (θ H : ℝ) (k : ℤ) :
    letI : NeZero r.den := ⟨r.den_nz⟩
    kernel H (θ*m) k =
    ZMod.stdAddChar (((numerator r*m:ℕ) : ZMod r.den) * (k : ZMod r.den)^2) *
      Complex.exp (-coefficient H ((θ-r)*m) * (k : ℂ)^2) := by
  have : NeZero r.den := ⟨r.den_nz⟩
  rw [kernel_eq, Nat.cast_mul, numerator, ZMod.natCast_zmod_val,
    show (r.num : ZMod r.den) * m * (k : ZMod r.den)^2 =
      ((r.num * (m:ℤ) * k^2 : ℤ) : ZMod r.den) by simp,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  unfold coefficient
  push_cast
  rw [Rat.cast_def]
  ring

theorem dilation {H : ℝ} (hh : 0 < H) (θ : ℝ) (r : ℚ) (p : ℕ × ℕ)
    (hm : (normForm p:ℝ) ≤ 8*H^2) {n : ℕ} (hn : 0 < n) :
    ‖(∑' k : ℤ, kernel H (θ*normForm p) k) - A r p *
      oscillatoryIntegral H ((θ-r)*normForm p)‖ ≤
      √π * H * dilationCost n * step r.den H ((θ-r)*H^4)^(2*n) := by
  have : NeZero r.den := ⟨r.den_nz⟩
  let a : ZMod r.den := ↑(numerator r * normForm p)
  let η := (θ-r)*(normForm p : ℝ)
  have hA : A r p = quadraticSum a / (r.den:ℂ) := by
    rw [A,arith,G_char]
    rfl
  simp_rw [kernel_split r (normForm p) θ H]
  rw [quadratic_gaussian_main_and_remainder a (coefficient_re_pos hh η), hA,
    integral_formula hh, add_sub_cancel_left]
  apply (gaussian_nonzero hh η a hn).trans
  have hr := radius_le hh (θ-r) hm r.den
  have hr0 := radius_pos hh (show 0 < (r.den:ℝ) by exact_mod_cast r.pos) η
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr (2*n))
      (Nat.cast_nonneg n.factorial)) (by positivity : 0 ≤ √π*H)) (budget_nonneg (2*n))).trans_eq
  rw [mul_pow]
  unfold dilationCost
  ring

end TwoSquares.Paper
