import GroupIntersective.Weight
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Fourier inversion and integrability of the first moment implied
by the cutoff bound of Lemma 8.1. -/
noncomputable section
open Real MeasureTheory
open scoped FourierTransform
namespace GroupIntersective

theorem real_transform (f : ℝ → ℂ) (θ : ℝ) :
    𝓕 f θ = ∫ u : ℝ, f u * e (-θ*u) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [smul_eq_mul,e,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_comm (f u)]
  congr 2
  ring

theorem transform_eq (w : ℝ → ℝ) :
    transform w = 𝓕 (fun t => (w t:ℂ)) := by
  ext t : 1
  exact (real_transform _ _).symm

theorem continuous_e : Continuous e := by
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
    (continuous_const (y := 2 * Real.pi * Complex.I)))

private theorem root_decay {s : ℝ} (hs : -1 < s) :
    Integrable (fun x : ℝ => |x|^s * exp (-Real.sqrt (|x|/2))) := by
  have hp : IntegrableOn (fun x : ℝ => |x|^s * exp (-Real.sqrt (|x|/2))) (Set.Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_rpow hs (show (0:ℝ) < 1/2 by norm_num)
      (show (0:ℝ) < (Real.sqrt 2)⁻¹ by positivity)).congr_fun _ measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    dsimp only
    rw [abs_of_pos hx',Real.sqrt_div hx'.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
    ring_nf
  rw [← integrableOn_univ,← Set.Iio_union_Ici (a:=(0:ℝ)),integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def,abs_neg,Set.neg_preimage,Set.neg_Iio,neg_zero]

namespace SmoothWeight
variable {w : ℝ → ℝ} (hw : SmoothWeight w)
include hw

theorem integrable : Integrable (fun x => (w x:ℂ)) := by
  have hc : Continuous (fun x => (w x:ℂ)) := Complex.continuous_ofReal.comp hw.smooth.continuous
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  intro x hx
  apply hw.support
  exact fun he => hx (by simp [he])

theorem continuous_transform : Continuous (transform w) := by
  rw [transform_eq]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hw.integrable

theorem integrable_transform : Integrable (transform w) := by
  obtain ⟨C,_,hc⟩ := hw.decay
  have ht := root_decay (s:=0) (by norm_num)
  simp only [rpow_zero,one_mul] at ht
  exact (ht.const_mul C).mono' hw.continuous_transform.aestronglyMeasurable
    (Filter.Eventually.of_forall hc)

theorem integrable_moment : Integrable (fun ξ : ℝ => |ξ| * ‖transform w ξ‖) := by
  obtain ⟨C,_,hc⟩ := hw.decay
  have ht := root_decay (s:=1) (by norm_num)
  simp only [rpow_one] at ht
  apply (ht.const_mul C).mono' ((continuous_id'.abs.mul
    hw.continuous_transform.norm).aestronglyMeasurable)
  filter_upwards with x
  change ‖|x| * ‖transform w x‖‖ ≤ C * (|x| * exp (-Real.sqrt (|x|/2)))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg x) (norm_nonneg _)),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)

theorem inversion (x : ℝ) :
    (w x:ℂ) = ∫ ξ : ℝ, transform w ξ * e (x * ξ) := by
  have ht := hw.integrable_transform
  rw [transform_eq] at ht
  have hc : Continuous (fun y => (w y:ℂ)) := Complex.continuous_ofReal.comp hw.smooth.continuous
  have he := hw.integrable.fourierInv_fourier_eq ht (hc.continuousAt (x:=x))
  rw [Real.fourierInv_eq_fourier_neg,real_transform,neg_neg,← transform_eq] at he
  exact he.symm

end SmoothWeight
end GroupIntersective
