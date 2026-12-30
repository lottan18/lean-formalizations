import Squares.Asymptotic

/-! The final change from Gaussian height to the original cutoff. -/
noncomputable section
open Filter
open scoped Topology
namespace Squares.UpperAsymptotic

def height (x : ℝ) : ℝ := Real.sqrt x / Real.log x
def scale (x : ℝ) : ℝ := Real.sqrt (Real.log x * Real.log (Real.log x))

theorem height_pos {x : ℝ} (hx : 1 < x) : 0 < height x :=
  div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.log_pos hx)

theorem log_height {x : ℝ} (hx : 1 < x) :
    Real.log (height x) = Real.log x / 2 - Real.log (Real.log x) := by
  rw [height, Real.log_div (Real.sqrt_pos.mpr (by linarith)).ne'
    (Real.log_pos hx).ne', Real.log_sqrt (by linarith)]

theorem height_square_ratio {x : ℝ} (hx : 1 < x) :
    x / (2 * height x ^ 2) = Real.log x ^ 2 / 2 := by
  unfold height
  rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ x)]
  field_simp [(Real.log_pos hx).ne', (by linarith : x ≠ 0)]
  ring

theorem height_le_sqrt {x : ℝ} (hlog : 1 ≤ Real.log x) : height x ≤ Real.sqrt x := by
  unfold height
  exact div_le_self (Real.sqrt_nonneg _) hlog

/-- Every fixed polynomial cost is absorbed by the restored Gaussian tail. -/
theorem height_pow_tail_le_one {x r : ℝ} (hx : 1 < x) (hr : 0 ≤ r)
    (hlog : max 1 r ≤ Real.log x) :
    height x ^ r * Real.exp (-x / (2 * height x ^ 2)) ≤ 1 := by
  have hL1 : 1 ≤ Real.log x := (le_max_left _ _).trans hlog
  have hrL : r ≤ Real.log x := (le_max_right _ _).trans hlog
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
  rw [neg_div, height_square_ratio hx, Real.rpow_def_of_pos (height_pos hx), ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  rw [log_height hx]
  have hmul := mul_le_mul_of_nonneg_right hrL (Real.log_pos hx).le
  have hnn := mul_nonneg hr hll
  nlinarith

theorem height_pow_tail_eventually (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ N : ℕ in atTop,
      height N ^ r * Real.exp (-(N : ℝ) / (2 * height N ^ 2)) ≤ 1 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 r), eventually_gt_atTop (1 : ℕ)] with N hL hN
  exact height_pow_tail_le_one (by exact_mod_cast hN) hr hL

theorem scale_height_lower {x : ℝ} (hx : 1 < x)
    (hL : 16 ≤ Real.log x) (hll : Real.log (Real.log x) ≤ Real.log x / 4) :
    scale x / 4 ≤ scale (height x) := by
  have hL0 : 0 < Real.log x := Real.log_pos hx
  have hll0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have hLH : Real.log x / 4 ≤ Real.log (height x) := by rw [log_height hx]; linarith
  have hLH0 : 0 < Real.log (height x) := lt_of_lt_of_le (by positivity) hLH
  have hs : Real.sqrt (Real.log x) ≤ Real.log x / 4 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hllH : Real.log (Real.log x) / 2 ≤ Real.log (Real.log (height x)) := by
    rw [← Real.log_sqrt hL0.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hL0) (hs.trans hLH)
  have hprod : (Real.log x * Real.log (Real.log x)) / 16 ≤
      Real.log (height x) * Real.log (Real.log (height x)) := by
    have hm := mul_le_mul hLH hllH (div_nonneg hll0 (by norm_num)) hLH0.le
    nlinarith [mul_nonneg hL0.le hll0]
  have hh := Real.sqrt_le_sqrt hprod
  unfold scale
  simpa only [Real.sqrt_div (mul_nonneg hL0.le hll0), show Real.sqrt 16 = 4 by norm_num] using hh

theorem loglog_le_quarter_eventually :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ Real.log x / 4 := by
  have h := Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 4)
  have h' := (Real.tendsto_log_atTop.eventually h)
  filter_upwards [h', Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hlog
  simp only [Real.norm_eq_abs, id_eq] at hx
  rw [abs_of_nonneg (Real.log_nonneg hlog), abs_of_nonneg (by linarith : 0 ≤ Real.log x)] at hx
  linarith

theorem log_height_tendsto : Tendsto (fun x => Real.log (height x)) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_
    (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [loglog_le_quarter_eventually, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  rw [log_height hx1]
  linarith

theorem height_tendsto : Tendsto height atTop atTop := by
  have h := Real.tendsto_exp_atTop.comp log_height_tendsto
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_def, Real.exp_log (height_pos hx)]

theorem scale_height_lower_eventually : ∀ᶠ N : ℕ in atTop,
    decayScale N / 4 ≤ scale (height N) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 16,
    tendsto_natCast_atTop_atTop.eventually loglog_le_quarter_eventually,
    eventually_gt_atTop (1 : ℕ)] with N hL hll hN
  exact scale_height_lower (by exact_mod_cast hN) hL hll

theorem exponential_rate_transfer {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * Real.exp (-c * scale (height N)) ≤
      Real.exp (-(c / 8) * decayScale N) := by
  filter_upwards [scale_height_lower_eventually,
    decayScale_tendsto_atTop.eventually_ge_atTop (8 * Real.log C / c)] with N hscale hlarge
  have hbound : Real.log C ≤ (c / 4) * decayScale N / 2 := by
    have := (div_le_iff₀ hc).mp hlarge
    nlinarith
  calc
    _ ≤ C * Real.exp (-(c / 4) * decayScale N) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
      nlinarith
    _ ≤ _ := by simpa only [show c / 4 / 2 = c / 8 by ring] using
      absorb_fixed_factor (c / 4) (decayScale N) C hC hbound

end Squares.UpperAsymptotic
