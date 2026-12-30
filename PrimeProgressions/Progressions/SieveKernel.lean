import Progressions.SieveFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-! Evaluation of the main term in the polynomial forms condition. -/
open MeasureTheory Set Filter
open scoped SchwartzMap
noncomputable section
namespace Progressions.Selberg

def core (v : ℝ × ℝ) := freq v.1 * freq v.2 / (freq v.1 + freq v.2)
def limiting (v : ℝ × ℝ) := ψ v.1 * ψ v.2 * core v
def packet (v : ℝ × ℝ) (x : ℝ) :=
  (signal v.1 * phase v.1 x) * (signal v.2 * phase v.2 x)

theorem packet_integrable :
    Integrable (Function.uncurry packet) (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Ioi 0))) := by
  have hi : Integrable (fun v : ℝ × ℝ => ‖signal v.1‖ * ‖signal v.2‖) :=
    signal.integrable.norm.mul_prod signal.integrable.norm
  have he := integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0
  refine (hi.mul_prod he).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold Function.uncurry packet phase freq
    fun_prop
  filter_upwards with u
  simp only [Function.uncurry,packet,norm_mul,norm_phase]
  rw [show (-2:ℝ)*u.2 = -u.2 + -u.2 by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem packet_eq (v : ℝ × ℝ) : (∫ x in Ioi 0, packet v x) = limiting v := by
  let a := -(freq v.1 + freq v.2)
  have ha : a.re < 0 := by simp [a]
  have he : packet v = fun x : ℝ => (signal v.1 * signal v.2) * Complex.exp (a*x) := by
    funext x
    rw [packet,phase,phase,show a * (x:ℂ) = -freq v.1*x + -freq v.2*x by unfold a; ring,
      Complex.exp_add]
    ring
  rw [he,integral_const_mul,integral_exp_mul_complex_Ioi ha,signal_apply,signal_apply]
  simp only [a,Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,limiting,core]
  ring

theorem limiting_integrable : Integrable limiting := by
  have h := packet_integrable.integral_prod_left
  exact h.congr (Eventually.of_forall fun v => packet_eq v)

theorem limiting_integral : (∫ v, limiting v) = 1 := by
  simp_rw [← packet_eq]
  rw [integral_integral_swap packet_integrable]
  have h (x : ℝ) : (∫ v, packet v x) = ((deriv χ x ^ 2 : ℝ) : ℂ) := by
    rw [Measure.volume_eq_prod]
    unfold packet
    rw [integral_prod_mul (fun t => signal t * phase t x) (fun t => signal t * phase t x),
      signal_integral,neg_mul_neg,← sq,Complex.ofReal_pow]
  simp_rw [h]
  rw [integral_complex_ofReal,normalize,Complex.ofReal_one]

end Progressions.Selberg
