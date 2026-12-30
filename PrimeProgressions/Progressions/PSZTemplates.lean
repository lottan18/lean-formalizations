import Progressions.PSZCompactFactor

/-! Convert the finite colour condition in the compact factor to finite
lists of measurable templates. The choice of a template may depend on
the base point. -/
noncomputable section
open Filter MeasureTheory MeasurableSpace Set
open scoped Classical symmDiff ENNReal
namespace Progressions.PSZ.Relative.Fibres
variable {R : Type} [CommRing R] {X Y : Type*} [m : MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : Action R μ} {S : Action R ν}
    {A : Set X} {D : Fibres T S} {π : X → Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [Countable R]

omit [IsProbabilityMeasure μ] in
private theorem reps {ε δ : ℝ} (hA : MeasurableSet A)
    (hs : D.Small A ε) (hd : 0 < δ) :
    ∃ F : Finset R, F.Nonempty ∧ ∃ U : Set Y, MeasurableSet U ∧ ν.real Uᶜ < δ ∧
      ∀ y ∈ U, ∀ g, ∃ t ∈ F, (D.law y).real
        ((T.move g 0 ⁻¹' A) ∆ (T.move t 0 ⁻¹' A)) < ε := by
  let G (F : Finset R) : Set Y := {y | ∀ g, ∃ t ∈ F, (D.law y).real
    ((T.move g 0 ⁻¹' A) ∆ (T.move t 0 ⁻¹' A)) < ε}
  have hm (F : Finset R) : MeasurableSet (G F) := by
    simp only [G,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
    refine MeasurableSet.iInter fun g => MeasurableSet.iUnion fun t =>
      MeasurableSet.inter ?_ (measurableSet_lt (D.meas _
        (((T.inv g 0).measurable hA).symmDiff ((T.inv t 0).measurable hA))) measurable_const)
    by_cases ht : t ∈ F <;> simp [ht]
  have hg : Monotone G := by
    intro F F' h y hy g
    obtain ⟨t,ht,he⟩ := hy g
    exact ⟨t,h ht,he⟩
  have hu : ∀ᵐ y ∂ν, y ∈ ⋃ F, G F := by
    obtain ⟨K,hK⟩ := hs
    filter_upwards [hK] with y hy
    obtain ⟨χ,hχ⟩ := hy
    refine mem_iUnion.mpr ⟨Finset.univ.image (Function.invFun χ),fun g => ?_⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (χ g)),
      hχ g _ (Function.invFun_eq ⟨g,rfl⟩).symm⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ν (⋃ F, G F))).comp
    (tendsto_measure_iUnion_atTop (μ:=ν) hg)
  have hlim : 1 - δ < (ν (⋃ F, G F)).toReal := by
    have eq : (⋃ F, G F) =ᵐ[ν] univ := by
      filter_upwards [hu] with y hy
      exact propext (iff_of_true hy (mem_univ y))
    rw [measure_congr eq,measure_univ,ENNReal.toReal_one]
    linarith
  obtain ⟨F,hF,h0⟩ := ((ht.eventually_const_lt hlim).and (eventually_ge_atTop ({0} : Finset R))).exists
  refine ⟨F,⟨0,h0 (Finset.mem_singleton_self _)⟩,G F,hm F,?_,fun _ h => h⟩
  change 1 - δ < ν.real (G F) at hF
  rw [measureReal_compl (hm F),probReal_univ]
  linarith

omit [Countable R] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma chooseFinite {I : Type} [Fintype I] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : I → Y → Prop) (hm : ∀ i, MeasurableSet {y | p i y}) :
    ∃ χ : Y → I, Measurable χ ∧ ∀ y, (∃ i, p i y) → p (χ y) y := by
  let F (y : Y) (i : I) := if p i y then true else false
  let sel (v : I → Bool) := if h : ∃ i, v i = true then h.choose else Classical.arbitrary I
  have hf : Measurable F :=
    measurable_pi_lambda _ fun i => Measurable.ite (hm i) measurable_const measurable_const
  refine ⟨sel ∘ F,(measurable_of_countable sel).comp hf,fun y h => ?_⟩
  have hx : ∃ i, F y i = true := by simpa [F] using h
  change p (sel (F y)) y
  rw [show sel (F y) = hx.choose from dif_pos hx]
  simpa [F] using hx.choose_spec


omit [Countable R] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma concentrated {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hp : D.Cuts π) {χ : Y → I} (hχ : Measurable χ) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂D.law y, χ (π x) = χ y := by
  have h : ∀ᵐ y ∂ν, ∀ i : I,
      (D.law y).real (π ⁻¹' (χ ⁻¹' {i})ᶜ) = ((χ ⁻¹' {i})ᶜ).indicator 1 y :=
    ae_all_iff.mpr fun i => hp.pure _ (hχ (measurableSet_singleton i)).compl
  filter_upwards [h] with y hy
  apply ae_iff.mpr
  have hz := hy (χ y)
  rw [Set.indicator_of_notMem (by simp)] at hz
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz

omit [Countable R] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma picked_meas {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {E : I → Set X} (hE : ∀ i, MeasurableSet (E i)) {χ : X → I} (hχ : Measurable χ) :
    MeasurableSet {x | x ∈ E (χ x)} := by
  have eq : {x | x ∈ E (χ x)} = ⋃ i, (χ ⁻¹' {i}) ∩ E i := by ext; simp
  rw [eq]
  exact MeasurableSet.iUnion fun i => (hχ (measurableSet_singleton _)).inter (hE i)


private lemma eventTemplates (hp : D.Cuts π) (hA : MeasurableSet[D.factor] A)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (K : ℕ) (E : Fin K → Set X), (∀ i, MeasurableSet (E i)) ∧
      ∀ g : R, ∃ χ : Y → Fin K, Measurable χ ∧
        μ.real ((T.move g 0 ⁻¹' A) ∆ {x | x ∈ E (χ (π x))}) ≤ δ := by
  have he : 0 < δ / 3 := by positivity
  obtain ⟨B,hB,hclose,hs⟩ := (D.measurable_factor.mp hA).2 _ he _ he
  obtain ⟨F,hF,U,hU,hu,hr⟩ := reps hB hs he
  let e := (Fintype.equivFin (↥F)).symm
  let E (i : Fin (Fintype.card (↥F))) := T.move (e i).val 0 ⁻¹' B
  have hm (i) : MeasurableSet (E i) := (T.inv _ _).measurable hB
  refine ⟨_,E,hm,fun g => ?_⟩
  let L := T.move g 0 ⁻¹' B
  have hL : MeasurableSet L := (T.inv _ _).measurable hB
  have : Nonempty (Fin (Fintype.card (↥F))) :=
    Nonempty.map e.symm hF.to_subtype
  obtain ⟨χ,hχ,hsel⟩ := chooseFinite
    (fun i y => (D.law y).real (L ∆ E i) < δ/3)
    (fun i => measurableSet_lt (D.meas _ (hL.symmDiff (hm i))) measurable_const)
  let V := {x | x ∈ E (χ (π x))}
  have hV : MeasurableSet V := picked_meas hm (hχ.comp hp.meas)
  have hb : μ.real (L ∆ V) ≤ δ/3 + ν.real Uᶜ := by
    rw [D.mass _ (hL.symmDiff hV)]
    have hi := integral_mono_ae (D.integrable (hL.symmDiff hV))
      ((integrable_const (μ:=ν) (δ/3)).add ((integrable_const (1:ℝ)).indicator hU.compl))
    have hle : (fun y => (D.law y).real (L ∆ V)) ≤ᵐ[ν]
        (fun _ => δ/3) + Uᶜ.indicator 1 := by
      filter_upwards [concentrated hp hχ] with y hy
      rw [Pi.add_apply]
      by_cases hy' : y ∈ U
      · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr hy'),add_zero]
        have eq : L ∆ V =ᵐ[D.law y] L ∆ E (χ y) := by
          filter_upwards [hy] with x hx
          apply propext; change x ∈ L ∆ V ↔ x ∈ L ∆ E (χ y); simp only [mem_symmDiff,V,mem_ofPred_eq,hx]
        refine (measureReal_congr eq).trans_le ?_
        apply le_of_lt (hsel y ?_)
        obtain ⟨t,ht,h⟩ := hr y hy' g
        exact ⟨e.symm ⟨t,ht⟩, by simpa [E,L] using h⟩
      · rw [Set.indicator_of_mem (mem_compl hy'),Pi.one_apply]
        exact measureReal_le_one.trans (le_add_of_nonneg_left he.le)
    refine (hi hle).trans ?_
    rw [integral_add' (integrable_const (μ:=ν) (δ/3)) ((integrable_const (1:ℝ)).indicator hU.compl),
      integral_const,probReal_univ,one_smul]
    exact le_of_eq (congrArg (_ + ·) (integral_indicator_one (μ:=ν) hU.compl))
  have hx : μ.real ((T.move g 0 ⁻¹' A) ∆ L) < δ/3 := by
    rw [symmDiff_comm,show L = _ from rfl,← preimage_symmDiff,
      (T.inv g 0).measureReal_preimage (hB.symmDiff (D.factor_le A hA)).nullMeasurableSet]
    exact hclose
  refine ⟨χ,hχ,(measureReal_symmDiff_le V (t:=L)).trans ?_⟩
  linarith


omit [Countable R] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma codebook {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (U : I → Set ℝ) (f : (I → Bool) → ℝ),
      (∀ i, MeasurableSet (U i)) ∧ (∀ z, |f z| ≤ B) ∧
      ∀ t : ℝ, |t| ≤ B → ∀ z : I → Bool, (∀ i, z i = true ↔ t ∈ U i) → |t - f z| < ε := by
  obtain ⟨J,hJ,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a:=-B) (b:=B)).totallyBounded ε he
  let I := ↥J
  let : Fintype I := hfin.fintype
  let f (z : I → Bool) : ℝ := if h : ∃ i, z i = true then h.choose.val else 0
  refine ⟨I,inferInstance,fun i => Metric.ball i.val ε,f,
    fun i => Metric.isOpen_ball.measurableSet,fun z => ?_,fun t ht z hz => ?_⟩
  · unfold f
    split
    · exact abs_le.mpr (hJ (Subtype.property _))
    · simpa using hB
  · obtain ⟨a,ha⟩ := mem_iUnion.mp (hcov (abs_le.mp ht))
    obtain ⟨ha',ha''⟩ := mem_iUnion.mp ha
    have h : ∃ i, z i = true := ⟨⟨a,ha'⟩,(hz _).mpr ha''⟩
    rw [show f z = h.choose.val from dif_pos h, ← Real.dist_eq]
    exact (hz h.choose).mp h.choose_spec


/-- The finite approximants are genuinely bounded by the same constant.
First quantize the range and then approximate the tests for membership
in each interval. -/
theorem Cuts.templates (hp : D.Cuts π) {φ : X → ℝ} (hφ : Measurable[D.factor] φ)
    {B ε : ℝ} (hc : ∀ x, |φ x| ≤ B) (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ (K : ℕ) (ψ : Fin K → X → ℝ), (∀ i, Measurable (ψ i)) ∧
      (∀ i x, |ψ i x| ≤ B) ∧ ∀ g : R, ∃ χ : Y → Fin K, Measurable χ ∧
      (∫ x, |φ (T.move g 0 x) - ψ (χ (π x)) x| ∂μ) ≤ ε := by
  obtain ⟨I,hI,U,f,hm,hf,hdec⟩ := codebook hB (half_pos he)
  let δ := (ε/2)/(2 * B * Fintype.card I + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose K E hE h using fun i => eventTemplates hp (hφ (hm i)) hd
  let J := ∀ i, Fin (K i)
  let e := Fintype.equivFin J
  let bits (a : J) (x : X) (i : I) := if x ∈ E i (a i) then true else false
  let ψ (k : Fin (Fintype.card J)) (x : X) := f (bits (e.symm k) x)
  refine ⟨_,ψ,fun k => ?_,fun _ _ => hf _,fun g => ?_⟩
  · exact (measurable_of_countable f).comp (measurable_pi_lambda _ fun i =>
      Measurable.ite (hE i _) measurable_const measurable_const)
  choose χ hχ hδ using fun i => h i g
  let z (y : Y) : J := fun i => χ i y
  refine ⟨e ∘ z,(measurable_of_countable e).comp (measurable_pi_lambda _ hχ),?_⟩
  let V (i : I) := (T.move g 0 ⁻¹' (φ ⁻¹' U i)) ∆ {x | x ∈ E i (χ i (π x))}
  let F := ⋃ i, V i
  have hF : MeasurableSet F := MeasurableSet.iUnion fun i =>
    ((T.inv _ _).measurable (D.factor_le _ (hφ (hm i)))).symmDiff
      (picked_meas (hE i) ((hχ i).comp hp.meas))
  have hsmall : μ.real F ≤ Fintype.card I * δ := by
    have h' := (measureReal_iUnion_fintype_le (μ:=μ) V).trans
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hδ i))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h'
  have hi := (integrable_const (μ:=μ) (ε/2)).add
      ((integrable_const (2*B)).indicator hF)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.add_apply,ψ,Function.comp_apply,Equiv.symm_apply_apply]
    by_cases hx : x ∈ F
    · rw [Set.indicator_of_mem hx]
      exact (abs_sub _ _).trans ((add_le_add (hc _) (hf _)).trans (by linarith))
    · rw [Set.indicator_of_notMem hx,add_zero]
      refine (hdec _ (hc _) _ fun i => ?_).le
      have hv : x ∉ V i := fun h' => hx (mem_iUnion.mpr ⟨i,h'⟩)
      simp only [V,mem_symmDiff,mem_preimage,mem_ofPred_eq] at hv
      simp only [bits,z,ite_eq_left_iff, Bool.false_eq_true,imp_false,not_not]
      tauto
  · rw [integral_add' (integrable_const (μ:=μ) (ε/2))
      ((integrable_const (2*B)).indicator hF),integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hF,smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 2 * B)
    have h₂ : δ * (2 * B * Fintype.card I + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith

end Progressions.PSZ.Relative.Fibres

