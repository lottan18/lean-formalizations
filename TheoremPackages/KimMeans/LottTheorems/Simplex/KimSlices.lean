import LottTheorems.Simplex.KimProduct
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! A right compact factor can be removed even if the chosen
fundamental domain is not invariant under rotations. Its slices
are fundamental domains for the same discrete group in P. -/
open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim

variable {G H : Type*} [Group G] [Group H] [Countable H]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def transversal (i : H →* G) (D : Set G) : Prop :=
  ∀ x : G, ∃! u : H, i u * x ∈ D

omit [LocallyCompactSpace G] [T2Space G] in
theorem transversal_measure (i : H →* G) (μ : Measure G) [μ.IsHaarMeasure]
    {D E A : Set G} (hd : MeasurableSet D) (he : MeasurableSet E)
    (td : transversal i D) (te : transversal i E)
    (ha : MeasurableSet A) (hi : ∀ (u : H) (x : G), i u * x ∈ A ↔ x ∈ A) :
    μ (A ∩ D) = μ (A ∩ E) := by
  let _ : MulAction H G := MulAction.compHom G i
  have : MeasurableConstSMul H G := ⟨fun u => measurable_const.mul measurable_id'⟩
  have : SMulInvariantMeasure H G μ := by
    constructor
    intro u B _
    exact measure_preimage_mul μ (i u) B
  have hD : IsFundamentalDomain H D μ := IsFundamentalDomain.mk' hd.nullMeasurableSet td
  have hE : IsFundamentalDomain H E μ := IsFundamentalDomain.mk' he.nullMeasurableSet te
  exact hD.measure_set_eq hE ha fun u => Set.ext (hi u)

theorem compact_slices (P K : Subgroup G) (hP : IsClosed (P:Set G))
    (hK : IsCompact (K:Set G)) (h : ∀ x : G, ∃ p : P, ∃ k : K, (p:G) * (k:G)⁻¹ = x)
    (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure P) [ν.IsHaarMeasure] (ρ : Measure K) [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ {J : Type} [Group J] [Countable J] (i : J →* P) (D : Set G) (E : Set P) (A : Set G),
      MeasurableSet D → MeasurableSet E → MeasurableSet A →
      transversal (P.subtype.comp i) D → transversal i E →
      (∀ (u : J) (x : G), (i u:G) * x ∈ A ↔ x ∈ A) →
      (∀ (k : K) (x : G), x * (k:G)⁻¹ ∈ A ↔ x ∈ A) →
      μ (A ∩ D) = c * ν ((Subtype.val ⁻¹' A) ∩ E) := by
  let _ : LocallyCompactSpace P := hP.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : BorelSpace P := inferInstanceAs (BorelSpace (Subtype (· ∈ P)))
  have : BorelSpace K := inferInstanceAs (BorelSpace (Subtype (· ∈ K)))
  have : SecondCountableTopology P := (show Topology.IsInducing (Subtype.val : P → G) from IsEmbedding.subtypeVal.isInducing).secondCountableTopology
  have : SecondCountableTopology K := (show Topology.IsInducing (Subtype.val : K → G) from IsEmbedding.subtypeVal.isInducing).secondCountableTopology
  obtain ⟨c,hc,ht,hc'⟩ := compact_parabolic_formula P K hP hK h μ ν ρ
  refine ⟨c,hc,ht,?_⟩
  intro J _ _ i D E A hd he ha td te hi hk
  let f := (A ∩ D).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (ha.inter hd)
  have hm : Measurable (Function.uncurry (fun (p : P) (k : K) => f ((p:G) * (k:G)⁻¹))) :=
    hf.comp (show Measurable (fun z : P × K => (z.1:G)*(z.2:G)⁻¹) by fun_prop)
  have hleft : (∫⁻ x, f x ∂μ) = μ (A ∩ D) := by
    simp [f,lintegral_indicator (ha.inter hd)]
  rw [← hleft, hc' _ hf, lintegral_lintegral_swap hm.aemeasurable]
  have hs (k : K) :
      (∫⁻ p : P, f ((p:G) * (k:G)⁻¹) ∂ν) = ν ((Subtype.val ⁻¹' A) ∩ E) := by
    let B : Set P := (fun p : P => (p:G) * (k:G)⁻¹) ⁻¹' D
    have hb : MeasurableSet B := hd.preimage (by fun_prop)
    have tb : transversal i B := by
      intro p
      simpa only [B, mem_preimage, Subgroup.coe_mul, mul_assoc, MonoidHom.comp_apply,
        Subgroup.subtype_apply] using td ((p:G) * (k:G)⁻¹)
    have ha' : MeasurableSet ((Subtype.val : P → G) ⁻¹' A) := ha.preimage measurable_subtype_coe
    rw [← transversal_measure i ν hb he tb te ha' (fun u x => hi u x)]
    have eq : (fun p : P => f ((p:G) * (k:G)⁻¹)) =
        ((Subtype.val ⁻¹' A) ∩ B).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext p
      have hh : (p:G) * (k:G)⁻¹ ∈ A ∩ D ↔ p ∈ ((Subtype.val ⁻¹' A) ∩ B) :=
        and_congr_left' (hk k p)
      by_cases hu : (p:G) * (k:G)⁻¹ ∈ A ∩ D
      · exact (indicator_of_mem hu _).trans (indicator_of_mem (hh.mp hu) (fun _ => (1:ℝ≥0∞))).symm
      · exact (indicator_of_notMem hu _).trans (indicator_of_notMem (mt hh.mpr hu) (fun _ => (1:ℝ≥0∞))).symm
    rw [eq, lintegral_indicator (ha'.inter hb)]
    simp
  simp_rw [hs]
  simp

end LottTheorems.Simplex.Kim
end
