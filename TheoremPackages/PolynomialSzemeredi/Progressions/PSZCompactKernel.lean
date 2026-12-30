import Progressions.PSZCompactRelative

/-!
# The primitive extension step

The proof in Bergelson--Leibman §§3.5--3.7, at the level of measurable
events. The input on the weak side is the conditional mixing estimate
of Corollary 2.9 in Cesàro L¹ form. The proof integrates the error term
directly instead of removing the sets with large errors.
-/

noncomputable section
open Filter Finset Polynomial MeasureTheory
open scoped Topology Classical symmDiff
namespace Progressions.PSZ.Relative
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {T : Action R μ} {S : Action R ν}

/-- The disintegration of a measure-preserving extension. Equivariance
is required only almost everywhere, separately for each test event. -/
structure Fibres (T : Action R μ) (S : Action R ν) where
  law : Y → Measure X
  prob : ∀ y, IsProbabilityMeasure (law y)
  meas : ∀ A : Set X, MeasurableSet A → Measurable fun y => (law y).real A
  mass : ∀ A : Set X, MeasurableSet A → μ.real A = ∫ y, (law y).real A ∂ν
  equiv : ∀ r s, ∀ A : Set X, MeasurableSet A → ∀ᵐ y ∂ν,
    (law y).real (T.move r s ⁻¹' A) = (law (S.move r s y)).real A

attribute [instance] Fibres.prob

namespace Fibres
variable (D : Fibres T S) {A : Set X}

def disp (A : Set X) (r : R) (y : Y) : ℝ :=
  (D.law y).real ((T.move r 0 ⁻¹' A) ∆ A)

theorem disp_meas (hA : MeasurableSet A) (r : R) : Measurable (D.disp A r) :=
  D.meas _ (((T.inv _ _).measurable hA).symmDiff hA)

/-- The finite colouring version of the diameter estimate for indicator
functions. The squared fibre L² distance is the mass of the symmetric
difference. The number of colours is uniform in y. -/
def Small (A : Set X) (ε : ℝ) :=
  ∃ K : ℕ, ∀ᵐ y ∂ν, ∃ χ : R → Fin K, ∀ x z, χ x = χ z →
    (D.law y).real ((T.move x 0 ⁻¹' A) ∆ (T.move z 0 ⁻¹' A)) < ε

theorem cover [Countable R] (hA : MeasurableSet A)
    {ε : ℝ} (hc : D.Small A ε) : ∃ K, Cover S (D.disp A) ε K := by
  obtain ⟨K,hK⟩ := hc
  have he : ∀ᵐ y ∂ν, ∀ x z, (D.law y).real
      ((T.move x 0 ⁻¹' A) ∆ (T.move z 0 ⁻¹' A)) = D.disp A (x-z) (S.move z 0 y) := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun z => ?_
    have hm := ((T.inv (x-z) 0).measurable hA).symmDiff hA
    have eq : T.move z 0 ⁻¹' (T.move (x-z) 0 ⁻¹' A) = T.move x 0 ⁻¹' A := by
      ext t
      simp only [Set.mem_preimage,← T.add,sub_add_cancel,zero_add]
    simpa only [Set.preimage_symmDiff,eq,disp] using D.equiv z 0 _ hm
  refine ⟨K,?_⟩
  filter_upwards [he,hK] with y hy h
  obtain ⟨χ,hχ⟩ := h
  exact ⟨χ,fun x z h => (hy x z).symm.trans_lt (hχ x z h)⟩

theorem integrable [IsFiniteMeasure ν] (hA : MeasurableSet A) :
    Integrable (fun y => (D.law y).real A) ν := by
  refine (integrable_const (μ:=ν) (1:ℝ)).mono' (D.meas A hA).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem base_pos [IsProbabilityMeasure ν] (hA : MeasurableSet A)
    {a : ℝ} (ha : a < μ.real A) : 0 < ν.real {y | a < (D.law y).real A} := by
  by_contra! h
  have hz := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (h.antisymm measureReal_nonneg)
  have hu : ∀ᵐ y ∂ν, (D.law y).real A ≤ a := ae_iff.mpr (by simpa only [not_le] using hz)
  have he := integral_mono_ae (D.integrable hA) (integrable_const a) hu
  rw [← D.mass _ hA,integral_const,probReal_univ,one_smul] at he
  exact ha.not_ge he

def error (B : κ → Set X) (y : Y) : ℝ :=
  |(D.law y).real (⋂ j, B j) - ∏ j, (D.law y).real (B j)|

theorem error_integrable [IsFiniteMeasure ν] {B : κ → Set X}
    (hB : ∀ j, MeasurableSet (B j)) : Integrable (D.error B) ν := by
  have hp : Integrable (fun y => ∏ j, (D.law y).real (B j)) ν := by
    have hm : Measurable (fun y => ∏ j, (D.law y).real (B j)) :=
      univ.measurable_prod (fun j _ => D.meas (B j) (hB j))
    refine (integrable_const (μ:=ν) (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun j _ => measureReal_nonneg)]
    exact prod_le_one (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
  exact ((D.integrable (MeasurableSet.iInter hB)).sub hp).abs



/-- The event in the weak directions. -/
def weakEvent (T : Action R μ) (A : Set X) (Q : κ → R[X]) (n : ℕ)
    (j : κ) : Set X := T.move 0 ((Q j).eval (n:R)) ⁻¹' A

/-- Conditional mixing in the weak directions for indicators of A. -/
def Mixes (A : Set X) (Q : κ → R[X]) :=
  Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ∫ y, D.error (weakEvent T A Q n) y ∂ν) / N)
    atTop (𝓝 0)

/-- A union bound on a single fibre. We only need the original paired
translations, so we pay for each of those rather than all cross terms. -/
private theorem pointwise (B : κ → Set X) (C : ι → Set X) (j : ι → κ) (y : Y)
    {a ε : ℝ} (ha : 0 < a) (hB : ∀ k, a < (D.law y).real (B k))
    (hd : ∀ i, (D.law y).real (C i ∆ B (j i)) < ε)
    (he : Fintype.card ι * ε ≤ a ^ Fintype.card κ / 2) :
    a ^ Fintype.card κ / 2 ≤ (D.law y).real (⋂ i, C i) + D.error B y := by
  have hsub : (⋂ k, B k) ⊆ (⋂ i, C i) ∪ ⋃ i, C i ∆ B (j i) := by
    intro x hx
    by_cases h : ∀ i, x ∈ C i
    · exact Or.inl (Set.mem_iInter.mpr h)
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_symmDiff.mpr
      (Or.inr ⟨Set.mem_iInter.mp hx (j i),hi⟩)⟩)
  have hu : (D.law y).real (⋃ i, C i ∆ B (j i)) ≤ a ^ Fintype.card κ / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum
      (s:=univ) (fun i _ => (hd i).le)).trans ?_)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using he
  have hl := (measureReal_mono (μ:=D.law y) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add_right hu _))
  have hp : a ^ Fintype.card κ ≤ ∏ k, (D.law y).real (B k) := by
    simpa only [prod_const,card_univ] using
      prod_le_prod (s:=univ) (fun _ _ => ha.le) (fun k _ => (hB k).le)
  have herr : (∏ k, (D.law y).real (B k)) - (D.law y).real (⋂ k, B k) ≤ D.error B y :=
    (abs_sub_le_iff.mp le_rfl).2
  linarith

/-- Translate the good-fibre conditions into a lower bound at each
time, with a single additive conditional mixing error. -/
theorem compare [IsFiniteMeasure ν] (hA : MeasurableSet A)
    (P : ι → R[X]) (Q : κ → R[X]) (j : ι → κ) (n : ℕ)
    {a ε : ℝ} (ha : 0 < a) (he : Fintype.card ι * ε ≤ a ^ Fintype.card κ / 2) :
    a ^ Fintype.card κ / 2 *
          ν.real (good S {y | a < (D.law y).real A} (D.disp A) P Q ε n) ≤
      μ.real (returns T A P (Q ∘ j) n) + ∫ y, D.error (weakEvent T A Q n) y ∂ν := by
  let B := weakEvent T A Q n
  let C i := T.move ((P i).eval (n:R)) ((Q (j i)).eval (n:R)) ⁻¹' A
  let G := good S {y | a < (D.law y).real A} (D.disp A) P Q ε n
  have hG : MeasurableSet G :=
    good_measurable S (measurableSet_lt measurable_const (D.meas A hA)) (D.disp_meas hA) P Q ε n
  have hC : MeasurableSet (returns T A P (Q ∘ j) n) :=
    MeasurableSet.iInter fun _ => (T.inv _ _).measurable hA
  have hB : ∀ k, MeasurableSet (B k) := fun _ => (T.inv _ _).measurable hA
  have eqB : ∀ᵐ y ∂ν, ∀ k, (D.law y).real (B k) =
      (D.law (S.move 0 ((Q k).eval (n:R)) y)).real A :=
    ae_all_iff.mpr fun _ => D.equiv 0 _ _ hA
  have eqC : ∀ᵐ y ∂ν, ∀ i, (D.law y).real (C i ∆ B (j i)) =
      D.disp A ((P i).eval (n:R)) (S.move 0 ((Q (j i)).eval (n:R)) y) := by
    refine ae_all_iff.mpr fun i => ?_
    have hm := ((T.inv ((P i).eval (n:R)) 0).measurable hA).symmDiff hA
    have eq : T.move 0 ((Q (j i)).eval (n:R)) ⁻¹' (T.move ((P i).eval (n:R)) 0 ⁻¹' A)
        = C i := by
      ext x
      simp only [C,Set.mem_preimage,← T.add,add_zero,zero_add]
    simpa only [Set.preimage_symmDiff,eq,disp,B,weakEvent] using D.equiv 0 ((Q (j i)).eval (n:R)) _ hm
  rw [mul_comm,← smul_eq_mul,← integral_indicator_const _ hG,D.mass _ hC,
    ← integral_add (D.integrable hC) (D.error_integrable hB)]
  apply integral_mono_ae ((integrable_const _).indicator hG)
    ((D.integrable hC).add (D.error_integrable hB))
  filter_upwards [eqB,eqC] with y hy hy'
  by_cases hg : y ∈ G
  · rw [Set.indicator_of_mem hg]
    exact D.pointwise B C j y ha
      (fun k => (hy k).symm ▸ (show a < (D.law _).real A from (hg k).1))
      (fun i => (hy' i).trans_lt ((hg (j i)).2 i)) he
  · rw [Set.indicator_of_notMem hg]
    exact add_nonneg measureReal_nonneg (abs_nonneg _)


/-- Compactness on the indicators used in the proof. At each prescribed
tolerance we may discard a small piece of A, as in §3.3. -/
def Compact : Prop :=
  ∀ A : Set X, MeasurableSet A → ∀ a : ℝ, 0 < a → a < μ.real A →
    ∀ ε : ℝ, 0 < ε → ∃ A' : Set X, A' ⊆ A ∧ MeasurableSet A' ∧
      a < μ.real A' ∧ D.Small A' ε

theorem recurrence [Countable R] [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hc : D.Compact) (hS : SZ S) (hA : MeasurableSet A) (hpos : 0 < μ.real A)
    (P : ι → R[X]) (Q : κ → R[X]) (j : ι → κ)
    (hP : ∀ i, (P i).eval 0 = 0) (hQ : ∀ k, (Q k).eval 0 = 0)
    (hm : ∀ A' : Set X, MeasurableSet A' → D.Mixes A' Q) :
    Lower (fun n => μ.real (returns T A P (Q ∘ j) n)) := by
  let a := μ.real A / 2
  have ha : 0 < a := by unfold a; positivity
  let ε := (a ^ Fintype.card κ / 2) / (Fintype.card ι + 1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have he' : Fintype.card ι * ε ≤ a ^ Fintype.card κ / 2 := by
    have hx : ε * (Fintype.card ι + 1 : ℝ) = a ^ Fintype.card κ / 2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨A',hsub,hA',ha',hsmall⟩ := hc A hA a ha (half_lt_self hpos) ε he
  obtain ⟨K,hK⟩ := D.cover hA' hsmall
  have hl := good_mean hS (measurableSet_lt measurable_const (D.meas A' hA'))
    (D.base_pos hA' ha') (D.disp_meas hA') P Q hP hQ hK
  refine hl.of_error (a:=a^Fintype.card κ / 2) (by positivity) (hm A' hA') (fun n => ?_)
  refine (D.compare hA' P Q j n ha he').trans (add_le_add_left ?_ _)
  exact measureReal_mono (Set.iInter_mono fun _ => Set.preimage_mono hsub)

/-- The weak action can have an inactive summand. First replace each
polynomial by its projection onto the active coordinates, then remove
repetitions before applying conditional mixing. -/
theorem sz_normalize [Countable R] [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hc : D.Compact) (hS : SZ S) (q : R[X] → R[X])
    (hq : ∀ p, p.eval 0 = 0 → (q p).eval 0 = 0)
    (hq' : ∀ p : R[X], ∀ n : ℕ,
      T.move 0 (p.eval (n:R)) = T.move 0 ((q p).eval (n:R)))
    (hm : ∀ (I : Type) [Fintype I] (Q : I → R[X]), Function.Injective Q →
      (∀ i, Q i ∈ Set.range q) → (∀ i, (Q i).eval 0 = 0) →
      ∀ A' : Set X, MeasurableSet A' → D.Mixes A' Q) :
    SZ T := by
  intro A hA hpos I hI P Q hP hQ
  let s := univ.image (q ∘ Q)
  let j (i : I) : ↥s := ⟨q (Q i),mem_image_of_mem (q ∘ Q) (mem_univ i)⟩
  have hs (k : ↥s) : ∃ i, q (Q i) = k.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp k.property
    exact ⟨i,hi⟩
  have hr (k : ↥s) : k.val ∈ Set.range q := by
    obtain ⟨i,hi⟩ := hs k
    exact ⟨Q i,hi⟩
  have hz (k : ↥s) : k.val.eval 0 = 0 := by
    obtain ⟨i,hi⟩ := hs k
    rw [← hi]
    exact hq _ (hQ i)
  have eq (n : ℕ) : returns T A P Q n = returns T A P (Subtype.val ∘ j) n := by
    have move (r w : R) (x : X) : T.move r w x = T.move r 0 (T.move 0 w x) := by
      rw [← T.add,add_zero,zero_add]
    apply congrArg Set.iInter
    ext i x
    simp only [Set.mem_preimage,Function.comp_apply,j]
    rw [move,move ((P i).eval (n:R)) ((q (Q i)).eval (n:R)),hq']
  simp_rw [eq]
  exact D.recurrence hc hS hA hpos P Subtype.val j hP hz
    (hm _ _ Subtype.val_injective hr hz)

/-- The primitive extension step with faithfully parametrised weak
directions. Includes the case with no compact motion. -/
theorem sz [Countable R] [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hc : D.Compact) (hS : SZ S)
    (hm : ∀ (I : Type) [Fintype I] (Q : I → R[X]), Function.Injective Q →
      (∀ i, (Q i).eval 0 = 0) → ∀ A' : Set X, MeasurableSet A' → D.Mixes A' Q) :
    SZ T := D.sz_normalize hc hS id (fun _ h => h) (fun _ _ => rfl)
      (fun I _ Q hi _ => hm I Q hi)

end Fibres
end Progressions.PSZ.Relative

