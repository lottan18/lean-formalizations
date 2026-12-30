import Progressions.PSZMixSquare
import Mathlib.Probability.Kernel.CompProdEqIff

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} {u : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F : Ω × Ω → ℝ} {φ : Ω → ℝ}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω]

private lemma conv_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] {F : X × Y → ℝ} {φ : Y → ℝ}
    (hF : Measurable F) (hφ : Measurable φ) :
    Measurable (fun x => ∫ y, F (x,y) * φ y ∂K x) :=
  ((hF.mul (hφ.comp measurable_snd)).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=K)).measurable

/-- The convolution remains measurable in the intermediate factor u. -/
lemma convolution_meas (hb : T.base ≤ u) (hu : u ≤ m)
    (hF : Measurable[u.prod u] F) (hφ : Measurable[u] φ) :
    Measurable[u] (convolution T F φ) := by
  let K : @Kernel Ω Ω u m :=
    (condExpKernel μ T.base).comap (id : Ω → Ω) (fun _ hs => hb _ hs)
  have hK : IsMarkovKernel K := ⟨fun x => by
    change IsProbabilityMeasure (condExpKernel μ T.base x)
    infer_instance⟩
  have hle : u.prod u ≤ u.prod m :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono hu)
  exact @conv_aux Ω Ω u m K hK F φ (hF.mono hle le_rfl) (hφ.mono hu le_rfl)

lemma law_equiv_event (r : R) {s : Set Ω} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, (T.law x) (T.move r ⁻¹' s) = (T.law (T.move r x)) s := by
  have ht := (T.inv r).measurable hs
  have h := proj_act T (good_ind s hs) r
  have he : T.act r (ind s) = ind (T.move r ⁻¹' s) := by
    ext x
    by_cases hx : T.move r x ∈ s <;> simp [ind,hx]
  rw [he] at h
  filter_upwards [h,condExpKernel_ae_eq_condExp (μ:=μ) T.le ht,
    (T.inv r).quasiMeasurePreserving.ae (condExpKernel_ae_eq_condExp (μ:=μ) T.le hs)]
    with x hx hx₁ hx₂
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (hx₁.trans (hx.symm.trans hx₂.symm))

/-- Simultaneous equivariance for all test sets, for almost every
point of the ambient space. -/
theorem law_equiv (r : R) :
    ∀ᵐ x ∂μ, (T.law x).map (T.move r) = T.law (T.move r x) := by
  let K := T.law.map (T.move r)
  let L := T.law.comap (T.move r) (T.inv r).measurable
  have hL : IsMarkovKernel L := ⟨fun x => by
    change IsProbabilityMeasure (T.law (T.move r x))
    infer_instance⟩
  have he : μ ⊗ₘ K = μ ⊗ₘ L := by
    apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.compProd_apply_prod hs ht,Measure.compProd_apply_prod hs ht]
    apply lintegral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [law_equiv_event T r ht] with x hx
    exact (Kernel.map_apply' T.law (T.inv r).measurable x ht).trans hx
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with x hx
  exact (Kernel.map_apply T.law (T.inv r).measurable x).symm.trans hx

end Progressions.PSZ.Mix.Rel
