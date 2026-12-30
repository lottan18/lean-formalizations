import Progressions.PSZCompactKernel
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# The compact factor of an extension

An event belongs to this factor if it admits arbitrarily close
approximations whose translates have finite fibre covers at the
prescribed scale. The cover size is uniform in the base point.
We show that this defines an invariant σ-algebra and that on this
factor the compactness input to the primitive extension step holds.
-/

noncomputable section
open Filter MeasureTheory MeasurableSpace
open scoped Classical symmDiff
namespace Progressions.PSZ.Relative.Fibres
variable {R : Type} [CommRing R] {X Y : Type*} [m : MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : Action R μ} {S : Action R ν}
    {A B : Set X} {D : Fibres T S} {ε δ : ℝ}

private theorem combine (op : Set X → Set X → Set X)
    (hm : ∀ x U V, T.move x 0 ⁻¹' op U V =
      op (T.move x 0 ⁻¹' U) (T.move x 0 ⁻¹' V))
    (hl : ∀ U V U' V', op U V ∆ op U' V' ⊆ (U ∆ U') ∪ (V ∆ V'))
    (hA : D.Small A ε) (hB : D.Small B δ) :
    D.Small (op A B) (ε+δ) := by
  obtain ⟨K,hK⟩ := hA
  obtain ⟨L,hL⟩ := hB
  let e := Fintype.equivFin (Fin K × Fin L)
  refine ⟨Fintype.card (Fin K × Fin L),?_⟩
  filter_upwards [hK,hL] with y hy hz
  obtain ⟨f,hf⟩ := hy
  obtain ⟨g,hg⟩ := hz
  refine ⟨fun x => e (f x,g x), fun x z h => ?_⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (e.injective h)
  rw [hm,hm]
  exact ((measureReal_mono (hl _ _ _ _)).trans (measureReal_union_le _ _)).trans_lt
    (add_lt_add (hf _ _ h₁) (hg _ _ h₂))

theorem Small.inter (hA : D.Small A ε) (hB : D.Small B δ) :
    D.Small (A ∩ B) (ε+δ) :=
  combine (· ∩ ·) (fun _ _ _ => rfl)
    (by intro U V U' V' t; simp only [Set.mem_symmDiff,Set.mem_union,Set.mem_inter_iff]; tauto) hA hB

theorem Small.union (hA : D.Small A ε) (hB : D.Small B δ) :
    D.Small (A ∪ B) (ε+δ) :=
  combine (· ∪ ·) (fun _ _ _ => rfl)
    (by intro U V U' V' t; simp only [Set.mem_symmDiff,Set.mem_union]; tauto) hA hB

theorem Small.diff (hA : D.Small A ε) (hB : D.Small B δ) :
    D.Small (A \ B) (ε+δ) :=
  combine (· \ ·) (fun _ _ _ => rfl)
    (by intro U V U' V' t; simp only [Set.mem_symmDiff,Set.mem_union,Set.mem_sdiff]; tauto) hA hB

theorem Small.move [Countable R] (hA : MeasurableSet A) (h : D.Small A ε)
    (r s : R) : D.Small (T.move r s ⁻¹' A) ε := by
  obtain ⟨K,hK⟩ := h
  have he : ∀ᵐ y ∂ν, ∀ x z, (D.law y).real
      ((T.move x 0 ⁻¹' (T.move r s ⁻¹' A)) ∆ (T.move z 0 ⁻¹' (T.move r s ⁻¹' A))) =
      (D.law (S.move r s y)).real ((T.move x 0 ⁻¹' A) ∆ (T.move z 0 ⁻¹' A)) := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun z => ?_
    have hm := ((T.inv x 0).measurable hA).symmDiff ((T.inv z 0).measurable hA)
    have heq (a : R) : T.move r s ⁻¹' (T.move a 0 ⁻¹' A) =
        T.move a 0 ⁻¹' (T.move r s ⁻¹' A) := by
      ext t
      simp only [Set.mem_preimage,← T.add,zero_add,add_zero,add_comm a r]
    simpa only [Set.preimage_symmDiff,heq] using D.equiv r s _ hm
  refine ⟨K,?_⟩
  filter_upwards [he,(S.inv r s).quasiMeasurePreserving.ae hK] with y hy hz
  obtain ⟨χ,hχ⟩ := hz
  exact ⟨χ,fun x z h => (hy x z).trans_lt (hχ x z h)⟩

variable (D) in
def Approximable (A : Set X) : Prop :=
  MeasurableSet A ∧ ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ E : Set X, MeasurableSet E ∧ μ.real (E ∆ A) < δ ∧ D.Small E ε

private theorem approx_combine [IsFiniteMeasure μ] (op : Set X → Set X → Set X)
    (hm : ∀ U V, MeasurableSet U → MeasurableSet V → MeasurableSet (op U V))
    (hl : ∀ U V U' V', op U V ∆ op U' V' ⊆ (U ∆ U') ∪ (V ∆ V'))
    (hs : ∀ U V ε δ, D.Small U ε → D.Small V δ → D.Small (op U V) (ε+δ))
    (hA : D.Approximable A) (hB : D.Approximable B) : D.Approximable (op A B) := by
  refine ⟨hm _ _ hA.1 hB.1,fun δ hd ε he => ?_⟩
  obtain ⟨U,hU,hu,hsu⟩ := hA.2 _ (half_pos hd) _ (half_pos he)
  obtain ⟨V,hV,hv,hsv⟩ := hB.2 _ (half_pos hd) _ (half_pos he)
  refine ⟨op U V,hm _ _ hU hV,?_,by simpa only [add_halves] using hs _ _ _ _ hsu hsv⟩
  refine ((measureReal_mono (hl _ _ _ _)).trans (measureReal_union_le _ _)).trans_lt ?_
  simpa only [add_halves] using add_lt_add hu hv

theorem Approximable.union [IsFiniteMeasure μ] (hA : D.Approximable A)
    (hB : D.Approximable B) : D.Approximable (A ∪ B) :=
  approx_combine (· ∪ ·) (fun _ _ h k => h.union k)
    (by intro U V U' V' t; simp only [Set.mem_symmDiff,Set.mem_union]; tauto)
    (fun _ _ _ _ => Small.union) hA hB

theorem Approximable.diff [IsFiniteMeasure μ] (hA : D.Approximable A)
    (hB : D.Approximable B) : D.Approximable (A \ B) :=
  approx_combine (· \ ·) (fun _ _ h k => h.diff k)
    (by intro U V U' V' t; simp only [Set.mem_symmDiff,Set.mem_union,Set.mem_sdiff]; tauto)
    (fun _ _ _ _ => Small.diff) hA hB

theorem Approximable.move [Countable R] (hA : D.Approximable A)
    (r s : R) : D.Approximable (T.move r s ⁻¹' A) := by
  refine ⟨(T.inv _ _).measurable hA.1,fun δ hd ε he => ?_⟩
  obtain ⟨E,hE,hclose,hsmall⟩ := hA.2 _ hd _ he
  refine ⟨_,(T.inv _ _).measurable hE,?_,hsmall.move hE r s⟩
  rwa [← Set.preimage_symmDiff,
    (T.inv _ _).measureReal_preimage (hE.symmDiff hA.1).nullMeasurableSet]


variable (D)

theorem approx_of_small (hA : MeasurableSet A) (h : ∀ ε, 0 < ε → D.Small A ε) :
    D.Approximable A :=
  ⟨hA,fun δ hd ε he => ⟨A,hA,by simpa using hd,h ε he⟩⟩

theorem approx_univ : D.Approximable Set.univ :=
  D.approx_of_small MeasurableSet.univ fun ε he =>
    ⟨1,Eventually.of_forall fun _ => ⟨fun _ => 0,fun _ _ _ => by simpa using he⟩⟩

/-- The relative compact factor for the first slot of T. -/
abbrev factor : MeasurableSpace X := generateFrom {A | D.Approximable A}

theorem factor_le : D.factor ≤ m := generateFrom_le fun _ h => h.1

private lemma near_ring [IsFiniteMeasure μ] {c : Set (Set X)} (hr : IsSetRing c)
    (hu : Set.univ ∈ c) (hle : generateFrom c ≤ m) (h : MeasurableSet[generateFrom c] A)
    {δ : ℝ} (hd : 0 < δ) : ∃ B ∈ c, μ.real (B ∆ A) < δ := by
  let : MeasurableSpace X := generateFrom c
  obtain ⟨B,hB,hclose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ:=μ.trim hle) hr
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr hu,by simp⟩
    rfl h (ENNReal.ofReal_pos.mpr hd)
  have hb : MeasurableSet[generateFrom c] B := measurableSet_generateFrom hB
  rw [trim_measurableSet_eq hle (hb.symmDiff h)] at hclose
  exact ⟨B,hB,ENNReal.toReal_lt_of_lt_ofReal hclose⟩

theorem measurable_factor [IsFiniteMeasure μ] :
    MeasurableSet[D.factor] A ↔ D.Approximable A := by
  refine ⟨fun h => ?_,fun h => measurableSet_generateFrom h⟩
  have hr : IsSetRing {A | D.Approximable A} :=
    ⟨by simpa using D.approx_univ.diff D.approx_univ,
      fun _ _ h k => Approximable.union h k,fun _ _ h k => Approximable.diff h k⟩
  refine ⟨D.factor_le _ h,fun δ hd ε he => ?_⟩
  obtain ⟨B,hB,hclose⟩ := near_ring (μ:=μ) hr D.approx_univ D.factor_le h (half_pos hd)
  obtain ⟨E,hE,hu,hsmall⟩ := (show D.Approximable B from hB).2 _ (half_pos hd) _ he
  refine ⟨E,hE,(measureReal_symmDiff_le A (t:=B)).trans_lt ?_,hsmall⟩
  simpa only [add_halves] using add_lt_add hu hclose

theorem stable [IsFiniteMeasure μ] [Countable R] (r s : R) :
    Measurable[D.factor,D.factor] (T.move r s) := fun _ h =>
  D.measurable_factor.mpr ((D.measurable_factor.mp h).move r s)


/-- The law on almost every fibre assigns mass one to the side of a
measurable cut containing the base point. This is all that is needed
from the factor map. -/
structure Cuts (π : X → Y) : Prop where
  meas : Measurable π
  pure : ∀ V : Set Y, MeasurableSet V → ∀ᵐ y ∂ν,
    (D.law y).real (π ⁻¹' V) = V.indicator 1 y

variable {D} {π : X → Y}

theorem Cuts.preimage (hp : D.Cuts π) {V : Set Y} (hV : MeasurableSet V) :
    μ.real (π ⁻¹' V) = ν.real V := by
  rw [D.mass _ (hp.meas hV),integral_congr_ae (hp.pure _ hV),integral_indicator_one hV]

private lemma same_side {U V : Set X} {σ : Measure X} [IsProbabilityMeasure σ]
    (hU : MeasurableSet U) (hV : MeasurableSet V) (he : σ.real U = σ.real V)
    (hz : σ.real U = 0 ∨ σ.real U = 1) : σ.real (U ∆ V) ≤ 0 := by
  rcases hz with h|h
  · have hs : U ∆ V ⊆ U ∪ V := by
      intro t
      simp only [Set.mem_symmDiff,Set.mem_union]
      tauto
    exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
      (by rw [← he,h,zero_add])
  · have hs : U ∆ V ⊆ Uᶜ ∪ Vᶜ := by
      intro t
      simp only [Set.mem_symmDiff,Set.mem_union,Set.mem_compl_iff]
      tauto
    exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
      (by rw [measureReal_compl hU,measureReal_compl hV,probReal_univ,← he,h]; norm_num)

theorem Cuts.small [Countable R] (hp : D.Cuts π) {V : Set Y} (hV : MeasurableSet V)
    (he : 0 < ε) : D.Small (π ⁻¹' V) ε := by
  have h : ∀ᵐ y ∂ν, ∀ x, (D.law y).real (T.move x 0 ⁻¹' (π ⁻¹' V)) =
      V.indicator 1 (S.move x 0 y) := by
    refine ae_all_iff.mpr fun x => ?_
    filter_upwards [D.equiv x 0 _ (hp.meas hV),
      (S.inv x 0).quasiMeasurePreserving.ae (hp.pure _ hV)] with y hy hz
    exact hy.trans hz
  refine ⟨2,?_⟩
  filter_upwards [h] with y hy
  refine ⟨fun x => if S.move x 0 y ∈ V then 1 else 0,fun x z hχ => ?_⟩
  apply lt_of_le_of_lt _ he
  apply same_side ((T.inv x 0).measurable (hp.meas hV)) ((T.inv z 0).measurable (hp.meas hV))
  · rw [hy,hy]
    by_cases hx : S.move x 0 y ∈ V <;> by_cases hz : S.move z 0 y ∈ V <;>
      simp [hx,hz] at hχ ⊢
  · rw [hy]
    by_cases hx : S.move x 0 y ∈ V <;> simp [hx]

theorem Cuts.base_le [Countable R] (hp : D.Cuts π) : Measurable[D.factor] π :=
  fun _ h => measurableSet_generateFrom
    (D.approx_of_small (hp.meas h) (fun _ he => hp.small h he))

/-- For any approximation E to A, a cut of small complement makes
the fibre error uniformly small. -/
theorem Cuts.localize [IsFiniteMeasure ν] (hp : D.Cuts π) (hA : MeasurableSet A)
    (hE : MeasurableSet B) (he : 0 < ε) (hclose : μ.real (B ∆ A) < δ * ε) :
    ∃ V : Set Y, MeasurableSet V ∧ ν.real Vᶜ < δ ∧
      ∀ᵐ y ∂ν, (D.law y).real ((B ∩ π ⁻¹' V) ∆ (A ∩ π ⁻¹' V)) ≤ ε := by
  let V := {y | (D.law y).real (B ∆ A) < ε}
  have hv : MeasurableSet V :=
    measurableSet_lt (D.meas _ (hE.symmDiff hA)) measurable_const
  refine ⟨V,hv,?_,?_⟩
  · apply (mul_lt_mul_iff_left₀ he).mp
    refine lt_of_le_of_lt ?_ hclose
    rw [← smul_eq_mul,← integral_indicator_const _ hv.compl,D.mass _ (hE.symmDiff hA)]
    refine integral_mono ((integrable_const _).indicator hv.compl)
      (D.integrable (hE.symmDiff hA)) (fun y => ?_)
    by_cases hy : y ∈ V
    · rw [Set.indicator_of_notMem (not_not.mpr hy)]
      exact measureReal_nonneg
    · rw [Set.indicator_of_mem (show y ∈ Vᶜ from hy)]
      exact le_of_not_gt hy
  · filter_upwards [hp.pure V hv] with y hy
    by_cases h : y ∈ V
    · refine le_trans (measureReal_mono ?_) (show (D.law y).real (B ∆ A) < ε from h).le
      intro t
      simp only [Set.mem_symmDiff,Set.mem_inter_iff]
      tauto
    · rw [Set.indicator_of_notMem h] at hy
      refine le_trans (measureReal_mono ?_) (hy.trans_le he.le)
      intro t
      simp only [Set.mem_symmDiff,Set.mem_inter_iff]
      tauto


theorem Small.of_close [Countable R] (h : D.Small B ε)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hclose : ∀ᵐ y ∂ν, (D.law y).real (B ∆ A) ≤ δ) :
    D.Small A (δ + ε + δ) := by
  have he : ∀ᵐ y ∂ν, ∀ x, (D.law y).real
      ((T.move x 0 ⁻¹' B) ∆ (T.move x 0 ⁻¹' A)) ≤ δ := by
    refine ae_all_iff.mpr fun x => ?_
    filter_upwards [D.equiv x 0 _ (hB.symmDiff hA),
      (S.inv x 0).quasiMeasurePreserving.ae hclose] with y hy hz
    rw [← Set.preimage_symmDiff]
    exact hy.trans_le hz
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  filter_upwards [he,hK] with y hy hz
  obtain ⟨χ,hχ⟩ := hz
  refine ⟨χ,fun x z heq => ?_⟩
  refine (measureReal_symmDiff_le _ (t:=T.move z 0 ⁻¹' B)).trans_lt
    (add_lt_add_of_lt_of_le ?_ (hy z))
  refine (measureReal_symmDiff_le _ (t:=T.move x 0 ⁻¹' B)).trans_lt
    (add_lt_add_of_le_of_lt ?_ (hχ _ _ heq))
  rw [symmDiff_comm]
  exact hy x

/-- The one-scale indicator form of the relative compactness
characterization in Bergelson--Leibman §3.3. -/
theorem Cuts.restrict [Countable R] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : D.Cuts π) (hA : D.Approximable A) (hd : 0 < δ) (he : 0 < ε) :
    ∃ V : Set Y, MeasurableSet V ∧ ν.real Vᶜ < δ ∧ D.Small (A ∩ π ⁻¹' V) ε := by
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨B,hB,hclose,hsmall⟩ := hA.2 _ (mul_pos hd he') _ he'
  obtain ⟨V,hV,hv,hnear⟩ := hp.localize hA.1 hB he' hclose
  refine ⟨V,hV,hv,?_⟩
  have hs := (hsmall.inter (hp.small hV he')).of_close
    (hA.1.inter (hp.meas hV)) (hB.inter (hp.meas hV)) hnear
  rwa [show ε/4 + (ε/4 + ε/4) + ε/4 = ε by ring] at hs

theorem Cuts.large_subset [Countable R] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : D.Cuts π) (hA : D.Approximable A) {a : ℝ} (ha : a < μ.real A) (he : 0 < ε) :
    ∃ E : Set X, E ⊆ A ∧ MeasurableSet[D.factor] E ∧ a < μ.real E ∧ D.Small E ε := by
  obtain ⟨V,hV,hv,hsmall⟩ := hp.restrict hA (sub_pos.mpr ha) he
  refine ⟨_,Set.inter_subset_left,(D.measurable_factor.mpr hA).inter (hp.base_le hV),?_,hsmall⟩
  have hsub : A ⊆ (A ∩ π ⁻¹' V) ∪ π ⁻¹' Vᶜ := by
    intro t
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_preimage,Set.mem_compl_iff]
    tauto
  have hl := (measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le _ _)
  rw [hp.preimage hV.compl] at hl
  linarith

theorem Cuts.compact [Countable R] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : D.Cuts π) (h : m ≤ D.factor) : D.Compact := by
  intro A hA a _ ha ε he
  obtain ⟨B,hsub,hB,hb,hs⟩ := hp.large_subset (D.measurable_factor.mp (h _ hA)) ha he
  exact ⟨B,hsub,D.factor_le B hB,hb,hs⟩

end Progressions.PSZ.Relative.Fibres

