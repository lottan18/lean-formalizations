import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One coordinate of the Poisson formula on a residue class. -/
noncomputable section
namespace TwoSquares.Paper
open scoped ContDiff FourierTransform SchwartzMap
open MeasureTheory Filter Real

theorem compact_iter {f : ℝ → ℂ} (hc : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hc
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem fourier_decay {f : ℝ → ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (ξ : ℝ) :
    (2*π*|ξ|)^n * ‖𝓕 f ξ‖ ≤ ∫ x, ‖iteratedDeriv n f x‖ := by
  have hi (m : ℕ) (_ : (m:ℕ∞) ≤ ⊤) : Integrable (iteratedDeriv m f) :=
    (hf.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport (compact_iter hc m)
  have hex := Real.fourier_iteratedDeriv hf hi (le_top : (n:ℕ∞) ≤ ⊤)
  calc
    _ = ‖𝓕 (iteratedDeriv n f) ξ‖ := by
      rw [hex]
      simp [norm_pow, abs_of_pos Real.pi_pos, Real.norm_eq_abs]
    _ ≤ _ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem fourier_rescale {δ : ℝ} (hd : 0 < δ) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun x : ℝ => f (δ*x)) t = (δ:ℂ)⁻¹ * 𝓕 f (t/δ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hh := Measure.integral_comp_mul_left
    (fun x : ℝ => Complex.exp (↑(-2 * π * x * (t/δ)) * Complex.I) • f x) δ
  rw [abs_of_pos (inv_pos.mpr hd), Complex.real_smul, Complex.ofReal_inv] at hh
  rw [← hh]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show -2*π*(δ*x)*(t/δ) = -2*π*x*t by field_simp]

theorem line_formula {f : ℝ → ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    (δ:ℂ) * ∑' k : ℤ, f (δ*(x+k)) =
      ∑' k : ℤ, 𝓕 f (k/δ) * fourier k (x : UnitAddCircle) := by
  let g : ℝ → ℂ := fun y => f (δ*y)
  have hg : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.mulLeft₀ δ hd.ne')
  have hgc : ContDiff ℝ ∞ g := hf.comp (contDiff_const.mul contDiff_id)
  have hh := (hg.toSchwartzMap hgc).tsum_eq_tsum_fourier x
  rw [SchwartzMap.fourier_coe] at hh
  change (∑' k : ℤ, f (δ*(x+k))) =
    ∑' k : ℤ, 𝓕 (fun y : ℝ => f (δ*y)) k * fourier k (x : UnitAddCircle) at hh
  rw [hh, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [fourier_rescale hd]
  have h0 : (δ:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

end TwoSquares.Paper
