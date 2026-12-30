import TwoSquares.PoissonLine
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace TwoSquares.Paper
open MeasureTheory Filter Real
open scoped ContDiff FourierTransform

def mode (n : ℕ) (k : ℤ) : ℝ := |(1:ℝ) / (k:ℝ)^n|
def budget (n : ℕ) : ℝ := ∑' k : ℤ, mode n k

theorem budget_nonneg (n : ℕ) : 0 ≤ budget n := tsum_nonneg fun _ => abs_nonneg _

theorem mode_sum {n : ℕ} (hn : 1 < n) : Summable (mode n) :=
  (Real.summable_one_div_int_pow.mpr hn).abs

theorem mode_bound {f : ℝ → ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} {M : ℝ} (hM : (∫ x, ‖iteratedDeriv n f x‖) ≤ M)
    {δ : ℝ} (hd : 0 < δ) {k : ℤ} (hk : k ≠ 0) :
    ‖𝓕 f (k/δ)‖ ≤ (M*δ^n)*mode n k := by
  have h := (fourier_decay hc hf n (k/δ)).trans hM
  have h1 : (1:ℝ) ≤ 2*π := by linarith [Real.pi_gt_three]
  have ht := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) h1) n)
    (norm_nonneg _)).trans h
  rw [abs_div, abs_of_pos hd, div_pow] at ht
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mode, abs_div, abs_one, abs_pow]
  field_simp at ht ⊢
  linarith

theorem line_error {f : ℝ → ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (hn : 1 < n) {M : ℝ} (hM : (∫ x, ‖iteratedDeriv n f x‖) ≤ M)
    {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    ‖(δ:ℂ) * ∑' k : ℤ, f (δ*(x+k)) - ∫ t, f t‖ ≤ (M*δ^n)*budget n := by
  rw [line_formula hc hf hd]
  let u (k : ℤ) := if k = 0 then (∫ t, f t) else (0:ℂ)
  let v (k : ℤ) := 𝓕 f (k/δ) * fourier k (x : UnitAddCircle) - u k
  have hv (k : ℤ) : ‖v k‖ ≤ M * δ^n * mode n k := by
    have h0 := (integral_nonneg (μ:=volume) (fun x => norm_nonneg (iteratedDeriv n f x))).trans hM
    by_cases hk : k = 0
    · subst k
      have he : 𝓕 f 0 = ∫ t, f t := by simp [Real.fourier_real_eq_integral_exp_smul]
      simp only [v,u,if_true,Int.cast_zero,zero_div,he, fourier_zero,mul_one,sub_self,norm_zero]
      unfold mode
      positivity
    · simp only [v,u,if_neg hk, sub_zero, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      exact mode_bound hc hf hM hd hk
  have hs := (mode_sum hn).mul_left (M*δ^n)
  have ht : Summable v := Summable.of_norm_bounded hs hv
  have hu : HasSum u (∫ t, f t) := hasSum_ite_eq 0 _
  have he := ht.hasSum.add hu
  simp only [v, sub_add_cancel] at he
  rw [he.tsum_eq, add_sub_cancel_right]
  simpa only [budget, tsum_mul_left] using (norm_tsum_le_tsum_norm ht.norm).trans
    (ht.norm.tsum_le_tsum hv hs)

end TwoSquares.Paper
