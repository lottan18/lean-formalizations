import GroupIntersective.BumpLimit
import Mathlib.Analysis.Real.Pi.Bounds

/-! The Fourier multiplier for one normalized interval average. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ContDiff Topology FourierTransform
namespace GroupIntersective.Cutoff

def cweight (k : ℕ) (x : ℝ) : ℂ := (weight k x:ℂ)

theorem cw_integrable (k : ℕ) : Integrable (cweight k) := by
  have hc : Continuous (cweight k) := Complex.continuous_ofReal.comp (weight_cont k)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  intro x hx
  exact weight_support k (show weight k x ≠ 0 from fun he => hx (by simp [cweight,he]))

theorem cw_deriv (k : ℕ) : deriv (cweight k) = fun x =>
    (cweight (k+1) (x+width k) - cweight (k+1) (x+ -width k)) / ((2*width k:ℝ):ℂ) := by
  funext x
  simpa only [cweight,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_neg,sub_eq_add_neg] using!
    (weight_deriv k x).ofReal_comp.deriv

theorem cw_translate (k : ℕ) (a t : ℝ) :
    (∫ x : ℝ, cweight k (x+a) * e (-t*x)) = e (t*a) * 𝓕 (cweight k) t := by
  rw [real_transform,← integral_add_right_eq_self
    (fun x : ℝ => cweight k x * e (-t*x)) a,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change cweight k (x+a) * e (-t*x) = e (t*a) * (cweight k (x+a) * e (-t*(x+a)))
  rw [mul_left_comm,← e_add,show t*a + -t*(x+a) = -t*x by ring]

theorem cw_ft_deriv (k : ℕ) (t : ℝ) :
    (2 * (Real.pi:ℂ) * Complex.I * t) * 𝓕 (cweight k) t =
    (e (t*width k) * 𝓕 (cweight (k+1)) t - e (t* -width k) * 𝓕 (cweight (k+1)) t) /
      ((2*width k:ℝ):ℂ) := by
  have hd : Differentiable ℝ (cweight k) :=
    fun x => (weight_deriv k x).ofReal_comp.differentiableAt
  have hi := (cw_integrable (k+1)).comp_add_right
  have hi' : Integrable (deriv (cweight k)) := by
    rw [cw_deriv]
    exact ((hi _).sub (hi _)).div_const _
  have he := congrFun (Real.fourier_deriv (cw_integrable k) hd hi') t
  rw [smul_eq_mul] at he
  rw [← he,real_transform,cw_deriv]
  have hInt (a : ℝ) : Integrable (fun x => cweight (k+1) (x+a) * e (-t*x)) :=
    (hi a).mul_bdd (c:=1) (continuous_e.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x => (e_norm _).le)
  simp only [div_mul_eq_mul_div, sub_mul]
  rw [integral_div,integral_sub (hInt _) (hInt _),cw_translate,cw_translate]

theorem cw_ft_le_one (k : ℕ) (t : ℝ) : ‖𝓕 (cweight k) t‖ ≤ 1 := by
  rw [real_transform]
  have h : ∀ x : ℝ, x ∉ Icc (0:ℝ) 1 → cweight k x * e (-t*x) = 0 := by
    intro x hx
    have he : weight k x = 0 := by_contra fun he => hx (weight_support k he)
    simp [cweight,he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  have hb : ∀ x ∈ Icc (0:ℝ) 1, ‖cweight k x * e (-t*x)‖ ≤ 1 := by
    intro x _
    rw [norm_mul,e_norm,mul_one,cweight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (weight_range k x).1]
    exact (weight_range k x).2
  simpa using norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Icc_lt_top hb

theorem cw_ft_step (k : ℕ) (t : ℝ) :
    (2 * π * |t|) * ‖𝓕 (cweight k) t‖ ≤
    ((k:ℝ)+16)*(k+17) * ‖𝓕 (cweight (k+1)) t‖ := by
  have he := congrArg (fun z : ℂ => ‖z‖) (cw_ft_deriv k t)
  have hw := width_pos k
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pi_pos.le,
    Complex.norm_I,mul_one,abs_of_pos hw] at he
  norm_num at he
  rw [he]
  refine le_trans (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)) ?_
  rw [norm_mul,norm_mul,e_norm,e_norm,width_eq]
  apply le_of_eq
  field_simp <;> ring

end GroupIntersective.Cutoff
