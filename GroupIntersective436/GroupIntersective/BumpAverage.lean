import GroupIntersective.Bump
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Lemma 8.1. We give the repeated interval-averaging construction
on [0,1], with a piecewise linear initial cutoff. The widths telescope. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ContDiff Topology
namespace GroupIntersective.Cutoff

def avg (r : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (∫ t in -r..r, f (x+t)) / (2*r)

theorem avg_const {r : ℝ} (hr : 0 < r) (c x : ℝ) : avg r (fun _ => c) x = c := by
  rw [avg,intervalIntegral.integral_const,smul_eq_mul,div_eq_iff (by positivity)]
  ring

theorem avg_bound {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {x y C : ℝ}
    (h : ∀ t ∈ Icc (-r) r, |f (x+t) - g (y+t)| ≤ C) :
    |avg r f x - avg r g y| ≤ C := by
  have hf' : Continuous (fun t => f (x+t)) := by fun_prop
  have hg' : Continuous (fun t => g (y+t)) := by fun_prop
  rw [avg,avg,← sub_div,← intervalIntegral.integral_sub
    (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),abs_div,
    abs_of_pos (show 0 < 2*r by positivity), div_le_iff₀ (by positivity)]
  have ha : -r ≤ r := by linarith
  rw [← Real.norm_eq_abs]
  have hb : |r - -r| = 2*r := by rw [abs_of_nonneg (by linarith)];ring
  rw [← hb]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
    rw [uIoc_of_le ha] at ht
    exact (Real.norm_eq_abs _).trans_le (h _ ⟨ht.1.le, ht.2⟩)

theorem avg_mem {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f)
    {x a b : ℝ} (h : ∀ t ∈ Icc (-r) r, f (x+t) ∈ Icc a b) :
    avg r f x ∈ Icc a b := by
  let c := (a+b)/2
  have hi := avg_bound hr hf (continuous_const (y:=c)) (x:=x) (y:=x) (C:=(b-a)/2)
    fun t ht => abs_le.mpr (by dsimp [c]; constructor <;> linarith [(h t ht).1,(h t ht).2])
  rw [avg_const hr, abs_le] at hi
  unfold c at hi
  constructor <;> linarith

theorem avg_deriv {f : ℝ → ℝ} (hf : Continuous f) (r x : ℝ) :
    HasDerivAt (avg r f) ((f (x+r) - f (x-r))/(2*r)) x := by
  let F (v : ℝ) := ∫ t in (0:ℝ)..v, f t
  have hF (v) : HasDerivAt F (f v) v :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : avg r f = fun x => (F (x+r)-F (x-r))/(2*r) := by
    funext y
    rw [avg,intervalIntegral.integral_comp_add_left,← sub_eq_add_neg]
    have ht := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hf.intervalIntegrable 0 (y-r)) (hf.intervalIntegrable (y-r) (y+r))
    unfold F
    rw [← ht,add_sub_cancel_left]
  rw [he]
  have hp := (hF (x+r)).comp x ((hasDerivAt_id' x).add_const r)
  have hm := (hF (x-r)).comp x ((hasDerivAt_id' x).sub_const r)
  simpa only [Function.comp_def,mul_one,Pi.sub_apply] using! (hp.sub hm).div_const (2*r)

theorem avg_cont {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    Continuous (avg r f) := continuous_iff_continuousAt.mpr fun x => (avg_deriv hf r x).continuousAt

def radius (k : ℕ) : ℝ := 1 / ((k:ℝ) + 16)
def width (k : ℕ) : ℝ := radius k - radius (k+1)

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity
theorem radius_le (k : ℕ) : radius k ≤ 1/16 := by
  unfold radius
  gcongr
  linarith [(Nat.cast_nonneg (α:=ℝ) k)]

theorem width_eq (k : ℕ) : width k = 1 / (((k:ℝ)+16)*(k+17)) := by
  unfold width radius
  push_cast
  field_simp
  ring

theorem width_pos (k : ℕ) : 0 < width k := by rw [width_eq]; positivity

theorem radius_limit : Tendsto radius atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)+16) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold radius
  simp only [one_div]
  exact h.inv_tendsto_atTop

end GroupIntersective.Cutoff
