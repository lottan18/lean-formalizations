import OddPowers.Global
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The Laplace integral in §2 of arXiv:2609.16595v1.
Use the permitted choice c₁ = ⋯ = cₛ = 0, with s < k since s is even
and k is odd. Evaluating the one-variable integral and raising it to the
sth power is the product version of (2.14)–(2.18). -/
noncomputable section
open Filter MeasureTheory Complex
open scoped Topology
namespace OddPowers

def kernel (k : ℕ) (z : ℂ) (x : ℝ) := Complex.exp (-z * (x:ℂ)^k)
def model (k : ℕ) (z : ℂ) := ∫ x in Set.Ioi (0:ℝ), kernel k z x
def gain (k : ℕ) := ∫ x in Set.Ioi (0:ℝ), Real.exp (-(x^k))

variable {k : ℕ} {z : ℂ}

@[fun_prop] lemma kernel_cont (k : ℕ) (z : ℂ) : Continuous (kernel k z) := by
  unfold kernel; fun_prop

lemma kernel_norm (k : ℕ) (z : ℂ) (x : ℝ) :
    ‖kernel k z x‖ = Real.exp (-z.re * x^k) := by
  rw [kernel,norm_exp,← ofReal_pow,mul_re]
  simp only [ofReal_re,ofReal_im,neg_re,mul_zero,sub_zero]

lemma kernel_integrable (hk : 0 < k) (hz : 0 < z.re) :
    IntegrableOn (kernel k z) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0)
    (by positivity : 0 < (k:ℝ)) hz
  simp only [Real.rpow_zero,one_mul,Real.rpow_natCast] at h
  exact h.mono' (kernel_cont k z).aestronglyMeasurable
    (ae_of_all _ (fun x => (kernel_norm k z x).le))

private lemma model_diff (hk : 0 < k) (hz : 0 < z.re) :
    DifferentiableAt ℂ (model k) z := by
  let U := {w : ℂ | z.re/2 < w.re}
  have hu : U ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds
    (show z.re/2 < z.re by linarith)
  let g (x : ℝ) := x^k * Real.exp (-(z.re/2) * x^k)
  let D (w : ℂ) (x : ℝ) := kernel k w x * (-(x:ℂ)^k)
  have hg : IntegrableOn g (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (show (-1:ℝ)<k by linarith [Nat.cast_nonneg (α:=ℝ) k])
      (by positivity : 0 < (k:ℝ)) (by positivity : 0 < z.re/2)
    simpa only [g,Real.rpow_natCast] using h
  have hb : ∀ᵐ x ∂volume.restrict (Set.Ioi (0:ℝ)), ∀ w ∈ U, ‖D w x‖ ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro w hw
    have hx' : 0 < x := hx
    change z.re/2 < w.re at hw
    unfold D
    rw [norm_mul,kernel_norm,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx',mul_comm]
    unfold g
    gcongr
  have hd (x : ℝ) (w : ℂ) : HasDerivAt (fun w => kernel k w x) (D w x) w := by
    simpa only [kernel,D,Pi.neg_apply,neg_mul,one_mul] using
      (((hasDerivAt_id' w).neg.mul_const ((x:ℂ)^k)).cexp)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=kernel k) (F':=D) hu (Eventually.of_forall fun w => (kernel_cont _ _).aestronglyMeasurable)
    (kernel_integrable hk hz) (show Continuous (D z) by unfold D; fun_prop).aestronglyMeasurable
    hb hg (ae_of_all _ (fun x w _ => hd x w))
  exact h.2.differentiableAt

lemma model_real (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    model k a = (a:ℂ)^((-(k:ℝ)⁻¹:ℝ):ℂ) * gain k := by
  let b := a^((k:ℝ)⁻¹)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b^k = a := Real.rpow_inv_natCast_pow ha.le hk.ne'
  have he (x : ℝ) : kernel k a x = (Real.exp (-((b*x)^k)):ℂ) := by
    rw [kernel,Complex.ofReal_exp,mul_pow,hb']
    push_cast
    rw [neg_mul]
  simp_rw [model,he]
  rw [integral_complex_ofReal,integral_comp_mul_left_Ioi (fun x => Real.exp (-(x^k))) _ hb,
    mul_zero,smul_eq_mul,ofReal_mul,← Complex.ofReal_cpow ha.le,Real.rpow_neg ha.le]
  rfl

theorem model_eval (hk : 0 < k) (hz : 0 < z.re) :
    model k z = z ^ ((-(k:ℝ)⁻¹:ℝ):ℂ) * gain k := by
  let U := {w : ℂ | 0 < w.re}
  let G (w : ℂ) := w ^ ((-(k:ℝ)⁻¹:ℝ):ℂ) * gain k
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear 0
  have hf : DifferentiableOn ℂ (model k) U :=
    fun _ hw => (model_diff hk hw).differentiableWithinAt
  have hg : DifferentiableOn ℂ G U := by
    intro w hw
    exact ((differentiableAt_id.cpow_const (c:=((-(k:ℝ)⁻¹:ℝ):ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).mul_const _).differentiableWithinAt
  have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 1))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (show (x:ℂ) ≠ 1 by exact_mod_cast (show (1:ℝ)<x from hx).ne')
  have he : ∃ᶠ w : ℂ in 𝓝[≠] 1, model k w = G w := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact model_real hk (zero_lt_one.trans hx)
  exact (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd ho) hU.isPreconnected (by simp [U]) he hz

end OddPowers
