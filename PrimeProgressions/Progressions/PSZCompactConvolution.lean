import Progressions.PSZCompactThreshold
import Progressions.PSZMixJoint
import Progressions.PSZMixLaw

/-!
# Invariant kernels give compact observables

On each fibre the translates of the convolution are obtained by applying
one bounded integral operator to the translates of its input. A single
finite cover bound, independent of the fibre, therefore suffices.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Classical ProbabilityTheory
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F : Ω × Ω → ℝ} {φ : Ω → ℝ}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω]

private lemma row_meas {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    (K : Kernel Y X) [IsMarkovKernel K] {F : X × X → ℝ} {f : X → ℝ}
    (hF : Measurable F) (hf : Measurable f) :
    Measurable (fun z : Y × X => ∫ w, F (z.2,w) * f w ∂K z.1) := by
  let L : Kernel (Y × X) X := K.comap (Prod.fst : Y × X → Y) measurable_fst
  have hL : IsMarkovKernel L := ⟨fun z => by
    change IsProbabilityMeasure (K z.1)
    infer_instance⟩
  have h : Measurable (fun z : (Y × X) × X => F (z.1.2,z.2) * f z.2) :=
    (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ:=L)).measurable

lemma convolution_shift {r : R} (hr : r ∈ fixed T F)
    (hF : Measurable F) (hφ : Measurable φ) :
    ∀ᵐ y ∂μ.trim T.le, ∀ᵐ x ∂T.law y,
      convolution T F φ (T.move r x) =
        ∫ z, F (x,z) * φ (T.move r z) ∂T.law y := by
  let p (z : Ω × Ω) := convolution T F φ (T.move r z.2) =
    ∫ w, F (z.2,w) * φ (T.move r w) ∂T.law z.1
  have hm : MeasurableSet[T.base.prod m] {z | p z} :=
    @measurableSet_eq_fun (Ω × Ω) ℝ (T.base.prod m) _ _ _ _
      (((convolution_meas T T.le le_rfl hF hφ).comp (T.inv r).measurable).comp
        (@measurable_snd Ω Ω T.base m))
      (@row_meas Ω Ω T.base m (condExpKernel μ T.base) _ F (φ ∘ T.move r) hF
        (hφ.comp (T.inv r).measurable))
  have hd : Measurable[m,T.base.prod m] (Function.diag : Ω → Ω × Ω) :=
    (measurable_id'' T.le).prodMk measurable_id
  refine @Measure.ae_ae_of_ae_compProd Ω Ω T.base m (μ.trim T.le)
    (condExpKernel μ T.base) _ _ p ?_
  rw [compProd_trim_condExpKernel T.le]
  refine (@ae_map_iff Ω (Ω × Ω) m (T.base.prod m) μ _
    (@Measurable.aemeasurable Ω (Ω × Ω) m (T.base.prod m) _ μ hd) p hm).mpr ?_
  filter_upwards [law_equiv T r] with x hx
  change (∫ z, F (T.move r x,z) * φ z ∂T.law (T.move r x)) = _
  have hi : Measurable (fun z => F (T.move r x,z) * φ z) :=
    (hF.comp measurable_prodMk_left).mul hφ
  rw [← hx,integral_map (T.inv r).measurable.aemeasurable hi.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => congrArg (· * φ (T.move r z))
    (fixed_apply T hr (x,z)))


theorem convolution_cover [Countable R] (c : R → R) (hc : ∀ r, c r ∈ fixed T F)
    (hF : Measurable F) (hφ : Measurable φ) {C B : ℝ}
    (hb : ∀ z, |F z| ≤ C) (hf : ∀ x, |φ x| ≤ B)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ᵐ y ∂μ.trim T.le, ∃ χ : R → Fin K, ∀ r s, χ r = χ s →
      let f x := |convolution T F φ (T.move (c r) x) - convolution T F φ (T.move (c s) x)|
      Integrable f (T.law y) ∧ (∫ x, f x ∂T.law y) ≤ ε := by
  let M := max 1 (max C B)
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨K,hK⟩ := Relative.hilbert_cover.{0} (X:=Ω) (I:=R) hm he
  have hshift : ∀ᵐ y ∂μ.trim T.le, ∀ r, ∀ᵐ x ∂T.law y,
      convolution T F φ (T.move (c r) x) =
        ∫ z, F (x,z) * φ (T.move (c r) z) ∂T.law y :=
    ae_all_iff.mpr fun r => convolution_shift T (hc r) hF hφ
  refine ⟨K,?_⟩
  filter_upwards [hshift] with y hy
  let u r := hilb (T.law y) (φ ∘ T.move (c r))
  let v x := hilb (T.law y) (fun z => F (x,z))
  have hu r : Good (T.law y) (φ ∘ T.move (c r)) :=
    good_bounded (hφ.comp (T.inv _).measurable) (fun _ => hf _)
  have hv x : Good (T.law y) (fun z => F (x,z)) :=
    good_bounded (hF.comp measurable_prodMk_left) (fun _ => hb _)
  have hu' r : ‖u r‖ ≤ M :=
    hilb_bound (hu r) hm.le (Eventually.of_forall fun _ =>
      (hf _).trans ((le_max_right C B).trans (le_max_right _ _)))
  have hv' x : ‖v x‖ ≤ M :=
    hilb_bound (hv x) hm.le (Eventually.of_forall fun _ =>
      (hb _).trans ((le_max_left C B).trans (le_max_right _ _)))

  have heq r : (convolution T F φ ∘ T.move (c r)) =ᵐ[T.law y] fun x => ⟪u r,v x⟫ := by
    filter_upwards [hy r] with x hx
    exact hx.trans (hilb_pair (hu r) (hv x)).symm
  have hint r : Integrable (fun x => ⟪u r,v x⟫) (T.law y) := by
    refine Integrable.congr ?_ (heq r)
    exact (good_bounded
      ((convolution_meas T T.le le_rfl hF hφ).comp (T.inv (c r)).measurable)
      (fun _ => convolution_bound T hb hf _)).int
  obtain ⟨χ,hχ⟩ := hK (T.law y) _ u v hu' hv' hint
  refine ⟨χ,fun r s hrs => ?_⟩
  have hx := ((heq r).sub (heq s)).fun_comp abs
  exact ⟨((hint r).sub (hint s)).abs.congr hx.symm,
    (integral_congr_ae hx).trans_le (hχ r s hrs)⟩

theorem convolution_compact [Countable R] (c : R → R) (hc : ∀ r, c r ∈ fixed T F)
    (hF : Measurable F) (hφ : Measurable φ) {C B : ℝ}
    (hb : ∀ z, |F z| ≤ C) (hf : ∀ x, |φ x| ≤ B)
    {U : Relative.Action R μ} {V : @Relative.Action R _ Ω T.base (μ.trim T.le)}
    (D : @Relative.Fibres R _ Ω Ω m T.base μ (μ.trim T.le) U V)
    (hm : ∀ r, U.move r 0 = T.move (c r)) (hl : ∀ y, @Relative.Fibres.law R _ Ω Ω m T.base _ _ U V D y = T.law y) :
    @Relative.Fibres.CompactFunction R _ Ω Ω m T.base _ _ U V D (convolution T F φ) := by
  refine ⟨convolution_meas T T.le le_rfl hF hφ,fun ε he => ?_⟩
  simp_rw [hm,hl]
  exact convolution_cover T c hc hF hφ hb hf he

end Progressions.PSZ.Mix.Rel

