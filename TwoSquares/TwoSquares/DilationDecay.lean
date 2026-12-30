import TwoSquares.LineError
import TwoSquares.Poisson.GaussianExpansion

/-! All orders of decay in the first Poisson frequency. -/
noncomputable section
namespace TwoSquares.Paper
open Real Poisson.Gaussian Poisson.GaussAlgebra
open scoped FourierTransform

theorem exp_mode (n : ℕ) {R : ℝ} (hR : 0 < R) {k : ℤ} (hk : k ≠ 0) :
    exp (-((k:ℝ)/R)^2) ≤ n.factorial * R^(2*n) * mode (2*n) k := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have ht := Real.pow_div_factorial_le_exp _ (sq_nonneg ((k:ℝ)/R)) n
  have hp : 0 < (((k:ℝ)/R)^2)^n / n.factorial := by positivity
  rw [exp_neg]
  apply (inv_anti₀ hp ht).trans_eq
  rw [mode, abs_div, abs_one, abs_of_pos (by rw [pow_mul]; positivity : (0:ℝ) < (k:ℝ)^(2*n)),
    ← pow_mul, div_pow]
  field_simp

def radius (H η q : ℝ) := q / (π * H) * (‖coefficient H η‖ / (coefficient H η).re)

theorem radius_pos {H q : ℝ} (hH : 0 < H) (hq : 0 < q) (η : ℝ) : 0 < radius H η q := by
  have h := coefficient_re_pos hH η
  have hn := norm_pos_iff.mpr (coefficient_ne_zero hH η)
  unfold radius
  positivity

theorem fourier_mode {H q : ℝ} (hH : 0 < H) (hq : 0 < q) (η : ℝ)
    (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    ‖𝓕 (fun x : ℝ => Complex.exp (-coefficient H η * (x:ℂ)^2)) ((k:ℝ)/q)‖ ≤
      (√π * H) * (n.factorial * radius H η q^(2*n) * mode (2*n) k) := by
  have hn := norm_pos_iff.mpr (coefficient_ne_zero hH η)
  have hpi := Real.pi_pos
  have h := coefficient_re_pos hH η
  rw [gaussian_fourier_norm h]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · rw [show √π * H = √(π * H^2) by rw [Real.sqrt_mul hpi.le,Real.sqrt_sq hH.le]]
    apply Real.sqrt_le_sqrt
    rw [← div_inv_eq_mul, ← inv_pow, ← coefficient_re]
    exact div_le_div_of_nonneg_left hpi.le h (Complex.re_le_norm _)
  · apply le_trans _ (exp_mode n (radius_pos hH hq η) hk)
    apply le_of_eq
    congr 1
    rw [radius, coefficient_re, Complex.normSq_eq_norm_sq]
    field_simp

private theorem sum_bound {f : ℤ → ℂ} {g : ℤ → ℝ} (hs : Summable g)
    (h : ∀ k, ‖f k‖ ≤ g k) : ‖∑' k, f k‖ ≤ ∑' k, g k := by
  have ht := (Summable.of_norm_bounded hs h).norm
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum h hs)

theorem gaussian_nonzero {H : ℝ} (hH : 0 < H) (η : ℝ) {q : ℕ} [NeZero q]
    (a : ZMod q) {n : ℕ} (hn : 0 < n) :
    ‖∑' k : ℤ, if k = 0 then 0 else (quadraticLinearSum a k / (q:ℂ)) *
      𝓕 (fun x : ℝ => Complex.exp (-coefficient H η * (x:ℂ)^2)) ((k:ℝ)/q)‖ ≤
      (√π * H) * (n.factorial * radius H η q^(2*n)) * budget (2*n) := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hp := radius_pos hH hq η
  let A := √π * H * (n.factorial * radius H η q^(2*n))
  have hA : 0 ≤ A := by unfold A; positivity
  have hs := (mode_sum (show 1 < 2*n by omega)).mul_left A
  rw [budget, ← tsum_mul_left]
  apply sum_bound hs
  intro k
  split
  · rw [norm_zero]
    exact mul_nonneg hA (abs_nonneg _)
  · rename_i hk
    rw [norm_mul, norm_div, Complex.norm_natCast]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one hq).mpr (quadraticLinearSum_norm_le _ _)))
    exact (fourier_mode hH hq η n hk).trans_eq (by unfold A; ring)

end TwoSquares.Paper
