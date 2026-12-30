import Progressions.PSZMixRelEvents
import Mathlib.Probability.Kernel.Condexp

/-! The relatively independent square over an invariant factor.

We construct the conditional laws on the ambient standard Borel space.
No standard Borel assumption is needed on the factor. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {f g : Ω → ℝ}

def tensor (f g : Ω → ℝ) (z : Ω × Ω) := f z.1 * g z.2

omit m in
lemma tensor_ind (s t : Set Ω) : tensor (ind s) (ind t) = ind (s ×ˢ t) := by
  ext z
  by_cases hs : z.1 ∈ s <;> by_cases ht : z.2 ∈ t <;>
    simp [ind,tensor,Set.mem_prod,hs,ht]

omit m in
lemma tensor_mul (f g : Ω → ℝ) :
    tensor f f * tensor g g = tensor (f*g) (f*g) := by
  ext z; simp only [tensor,Pi.mul_apply,mul_mul_mul_comm]

def System.diag (r : R) := Prod.map (T.move r) (T.move r)

lemma diag_tensor (r : R) (f g : Ω → ℝ) :
    tensor f g ∘ T.diag r = tensor (T.act r f) (T.act r g) := rfl

variable [IsProbabilityMeasure μ] [StandardBorelSpace Ω]

def System.law : Kernel Ω Ω :=
  (condExpKernel μ T.base).comap (id : Ω → Ω) (fun _ hs => T.le _ hs)

instance : IsMarkovKernel T.law := ⟨fun x => by
  change IsProbabilityMeasure (condExpKernel μ T.base x)
  infer_instance⟩

lemma law_apply (x : Ω) : T.law x = condExpKernel μ T.base x := rfl

def System.square : Measure (Ω × Ω) := μ ⊗ₘ T.law

instance : IsProbabilityMeasure T.square := by unfold System.square; infer_instance

def convolution (F : Ω × Ω → ℝ) (f : Ω → ℝ) (x : Ω) :=
  ∫ y, F (x,y) * f y ∂T.law x

lemma square_integral {h : Ω × Ω → ℝ} (hh : Integrable h T.square) :
    mean T.square h = ∫ x, ∫ y, h (x,y) ∂T.law x ∂μ :=
  Measure.integral_compProd hh

lemma mean_tensor (hg : Good μ g) (h : Integrable (tensor f g) T.square) :
    mean T.square (tensor f g) = mean μ (f * T.proj g) := by
  rw [square_integral T h]
  apply integral_congr_ae
  filter_upwards [condExp_ae_eq_integral_condExpKernel T.le hg.int] with x hx
  simp only [tensor,integral_const_mul,Pi.mul_apply,System.proj,hx,law_apply]

lemma square_rectangle {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    T.square.real (s ×ˢ t) = mean μ (ind s * T.proj (ind t)) := by
  rw [← mean_tensor T (good_ind t ht) ?_,tensor_ind,mean]
  · exact (integral_indicator_one (hs.prod ht)).symm
  · rw [tensor_ind]
    exact (good_ind _ (hs.prod ht)).int

lemma square_fst : MeasurePreserving Prod.fst T.square μ :=
  ⟨measurable_fst,Measure.fst_compProd μ T.law⟩

lemma square_snd : MeasurePreserving Prod.snd T.square μ := by
  refine ⟨measurable_snd,Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply measurable_snd ht,show Prod.snd ⁻¹' t = (Set.univ : Set Ω) ×ˢ t by
    ext z; simp]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change T.square.real _ = μ.real t
  rw [square_rectangle T MeasurableSet.univ ht,show ind (Set.univ : Set Ω) = 1 by
    ext; simp [ind],one_mul,mean,System.proj,integral_condExp T.le]
  exact integral_indicator_one ht

lemma square_inv (r : R) : MeasurePreserving (T.diag r) T.square T.square := by
  have hm : Measurable (T.diag r) := (T.inv r).measurable.prodMap (T.inv r).measurable
  refine ⟨hm,Measure.ext_prod ?_⟩
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht),System.diag,Set.preimage_prod_map_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change T.square.real _ = T.square.real _
  rw [square_rectangle T ((T.inv r).measurable hs) ((T.inv r).measurable ht),
    square_rectangle T hs ht,← mean_act T r ((good_ind s hs).mul ((good_ind t ht).proj T)),map_mul]
  have he (s : Set Ω) : ind (T.move r ⁻¹' s) = T.act r (ind s) := by
    ext x; simp [ind,Set.indicator,Set.mem_preimage]
  rw [he s,he t]
  exact integral_congr_ae (EventuallyEq.rfl.mul (proj_act T (good_ind t ht) r).symm)

lemma Good.tensor (hf : Good μ f) (hg : Good μ g) : Good T.square (Rel.tensor f g) := by
  have hcomp {p : Ω × Ω → Ω} (hp : MeasurePreserving p T.square μ)
      {v : Ω → ℝ} (hv : Good μ v) : Good T.square (v ∘ p) := by
    obtain ⟨h,K,hK,hv⟩ := hv
    exact ⟨h.comp hp.measurable,K,hK,hp.quasiMeasurePreserving.ae hv⟩
  exact (hcomp (square_fst T) hf).mul (hcomp (square_snd T) hg)

/-- Tensor correlations on the relative square are squared L² norms
of the corresponding conditional correlations. -/
lemma square_pair (hf : Good μ f) (hg : Good μ g) :
    ⟪hilb T.square (tensor g g),hilb T.square (tensor f f)⟫ =
      ‖hilb μ (T.proj (f*g))‖ ^ 2 := by
  rw [hilb_pair (hg.tensor T hg) (hf.tensor T hf),tensor_mul,
    mean_tensor T (hf.mul hg) (((hf.mul hg).tensor T (hf.mul hg)).int),
    mean_proj T (hf.mul hg) ((hf.mul hg).proj T) (proj_meas T _),
    ← real_inner_self_eq_norm_sq,hilb_pair ((hf.mul hg).proj T) ((hf.mul hg).proj T)]

end Progressions.PSZ.Mix.Rel
