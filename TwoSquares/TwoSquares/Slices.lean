import TwoSquares.LineError
import TwoSquares.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-! The smooth factor left by the zero Gaussian frequency in §5. -/
noncomputable section
namespace TwoSquares.Paper
open MeasureTheory Real
open scoped ContDiff

@[fun_prop] theorem smooth_cast : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) :=
  Complex.ofRealCLM.contDiff

def slice (u : ℝ → ℂ) (b t y x : ℝ) : ℂ :=
  u x * base t (x,y) ^ (b:ℂ)

lemma base_slit (t y x : ℝ) : base t (x,y) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

theorem slice_smooth {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (b t y : ℝ) :
    ContDiff ℝ ∞ (slice u b t y) := by
  apply hu.mul
  rw [contDiff_iff_contDiffAt]
  intro x
  have hh : AnalyticAt ℂ (fun z : ℂ => z^(b:ℂ)) (base t (x,y)) :=
    analyticAt_id.cpow analyticAt_const (base_slit t y x)
  have hc : ContDiff ℝ ∞ (fun v : ℝ => base t (v,y)) := by
    unfold base
    fun_prop
  exact (hh.contDiffAt.restrict_scalars ℝ).comp x (hc.contDiffAt)

theorem slice_compact {u : ℝ → ℂ} (hu : HasCompactSupport u) (b t y : ℝ) :
    HasCompactSupport (slice u b t y) := hu.mul_right

lemma base_deriv (t y x : ℝ) :
    HasDerivAt (fun v => base t (v,y)) (-4 * π * t * Complex.I * x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).add_const (y^2)).const_mul (2*π*t)).ofReal_comp
  unfold base
  convert! (h.mul_const Complex.I).const_sub 1 using 1
  push_cast
  ring

def multX (u : ℝ → ℂ) (x : ℝ) := (x:ℂ) * u x

def factor (b t : ℝ) : ℂ := -4 * π * t * Complex.I * b

lemma multX_smooth {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (multX u) := by
  apply ContDiff.mul _ hu
  fun_prop

theorem slice_deriv {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (b t y : ℝ) :
    deriv (slice u b t y) = slice (deriv u) b t y +
      fun x => factor b t * slice (multX u) (b-1) t y x := by
  funext x
  have h := (Complex.hasStrictDerivAt_cpow_const (c:=(b:ℂ)) (base_slit t y x)).hasDerivAt.comp
    x (base_deriv t y x)
  have hh := ((hu.differentiable (by simp) x).hasDerivAt.mul h).deriv
  convert! hh using 1
  simp only [Function.comp_apply, slice, multX, factor, Pi.add_apply, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem slice_bound (u : ℝ → ℂ) {b : ℝ} (hb : b ≤ 0) (t y x : ℝ) :
    ‖slice u b t y x‖ ≤ ‖u x‖ := by
  rw [slice, norm_mul, Complex.norm_cpow_real]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have h1 : 1 ≤ ‖base t (x,y)‖ := by
    simpa using (Complex.re_le_norm (base t (x,y)))
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 hb

end TwoSquares.Paper
