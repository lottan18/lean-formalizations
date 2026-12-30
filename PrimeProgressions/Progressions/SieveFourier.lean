import Progressions.SmoothWeight

/-! Fourier inversion for the selected weight and its derivative.
The latter will evaluate the main term after the Euler products. -/

open MeasureTheory Real Set Filter
open scoped ContDiff SchwartzMap FourierTransform
noncomputable section
namespace Progressions.Selberg

def weighted : 𝓢(ℝ, ℂ) :=
  let r : ℝ → ℂ := fun x => Complex.exp x * χ x
  have hc : HasCompactSupport r :=
    (compact.comp_left (g:=Complex.ofRealCLM) (map_zero _)).mul_left
  have hd : ContDiff ℝ ∞ r :=
    Complex.ofRealCLM.contDiff.cexp.mul (Complex.ofRealCLM.contDiff.comp smooth)
  hc.toSchwartzMap hd

def ψ : 𝓢(ℝ, ℂ) := 𝓕 weighted

def phase (t x : ℝ) : ℂ := Complex.exp (-freq t * x)

theorem inverse (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ t : ℝ, (𝓕 f) t * phase t x) = Complex.exp (-x) * f x := by
  have he : (𝓕⁻ (⇑(𝓕 f : 𝓢(ℝ, ℂ)))) x = f x := by rw [← SchwartzMap.fourierInv_coe]; simp
  rw [Real.fourierInv_eq'] at he
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [phase,smul_eq_mul,← mul_assoc,← Complex.exp_add,mul_comm]
  congr 2
  simp [freq,inner]
  ring

lemma phase_pow {R : ℝ} {d : ℕ} (hd : 0 < d) (t : ℝ) :
    phase t (Real.log d / Real.log R) = (d:ℂ)^(-z R t) := by
  rw [phase,Complex.cpow_def_of_ne_zero (by exact_mod_cast hd.ne'),Complex.ofReal_div,
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast,z]
  congr 1
  ring

theorem inversion : Inversion χ ψ := by
  intro R _ d hd
  simp_rw [← phase_pow hd]
  unfold ψ
  rw [inverse]
  let x := Real.log d / Real.log R
  change (χ x : ℂ) = Complex.exp (-(x:ℂ)) * (Complex.exp x * (χ x : ℂ))
  rw [← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]


def grad : 𝓢(ℝ, ℂ) := weighted - SchwartzMap.derivCLM ℝ ℂ weighted
def signal : 𝓢(ℝ, ℂ) := 𝓕 grad

theorem signal_apply (t : ℝ) : signal t = ψ t * freq t := by
  have he : ⇑(SchwartzMap.derivCLM ℝ ℂ weighted) = deriv (⇑weighted) :=
    funext fun x => SchwartzMap.derivCLM_apply _ _ x
  have hi : Integrable (deriv (⇑weighted)) := by
    rw [← he]
    exact (SchwartzMap.derivCLM ℝ ℂ weighted).integrable
  have ht : (𝓕 (SchwartzMap.derivCLM ℝ ℂ weighted) : 𝓢(ℝ, ℂ)) t =
      2 * (π:ℂ) * Complex.I * t * ψ t := by
    rw [SchwartzMap.fourier_coe,he,Real.fourier_deriv weighted.integrable
      weighted.differentiable hi,ψ,SchwartzMap.fourier_coe]
    rfl
  rw [signal,grad,sub_eq_add_neg,FourierTransform.fourier_add,FourierTransform.fourier_neg,← sub_eq_add_neg,sub_apply,ht,← show ψ = 𝓕 weighted from rfl]
  unfold freq
  ring

theorem weighted_deriv (x : ℝ) :
    deriv (⇑weighted) x = Complex.exp x * ((χ x : ℂ) + ((deriv χ x : ℝ) : ℂ)) := by
  have ht := ((hasDerivAt_id' x).ofReal_comp.cexp).mul
    (((smooth.differentiable (by simp)) x).hasDerivAt.ofReal_comp)
  simpa [mul_add] using! ht.deriv

theorem signal_integral (x : ℝ) :
    (∫ t : ℝ, signal t * phase t x) = -((deriv χ x : ℝ) : ℂ) := by
  unfold signal
  rw [inverse,grad,sub_apply,SchwartzMap.derivCLM_apply,weighted_deriv]
  change Complex.exp (-(x:ℂ)) * (Complex.exp x * (χ x:ℂ) - _) = _
  rw [← mul_sub,← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
  ring

@[simp] theorem norm_phase (t x : ℝ) : ‖phase t x‖ = Real.exp (-x) := by
  simp [phase,Complex.norm_exp]

end Progressions.Selberg
