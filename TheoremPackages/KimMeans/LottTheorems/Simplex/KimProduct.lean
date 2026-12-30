import LottTheorems.Simplex.KimCompact

/-! The compact-parabolic product formula. The constant is fixed
independently of the heights and of the integrand. The use of k⁻¹
keeps the two-sided action a left action. -/
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal Pointwise
noncomputable section
namespace LottTheorems.Simplex.Kim

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem compact_parabolic_formula (P K : Subgroup G) (hP : IsClosed (P:Set G))
    (hK : IsCompact (K:Set G)) (h : ∀ x : G, ∃ p : P, ∃ k : K, (p:G) * (k:G)⁻¹ = x)
    (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure P) [ν.IsHaarMeasure] (ρ : Measure K) [ρ.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = c * ∫⁻ p, ∫⁻ k, f ((p:G) * (k:G)⁻¹) ∂ρ ∂ν := by
  let _ : LocallyCompactSpace P := hP.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : BorelSpace P := inferInstanceAs (BorelSpace (Subtype (· ∈ P)))
  have : BorelSpace K := inferInstanceAs (BorelSpace (Subtype (· ∈ K)))
  have : SecondCountableTopology P := (show Topology.IsInducing (Subtype.val : P → G) from IsEmbedding.subtypeVal.isInducing).secondCountableTopology
  have : SecondCountableTopology K := (show Topology.IsInducing (Subtype.val : K → G) from IsEmbedding.subtypeVal.isInducing).secondCountableTopology
  let _ : MulAction (P × K) G := leftRight P K
  have hcont : ContinuousSMul (P × K) G := by
    constructor
    change Continuous (fun z : (P × K) × G => (z.1.1:G) * z.2 * (z.1.2:G)⁻¹)
    fun_prop
  have ht : MulAction.IsPretransitive (P × K) G := by
    have he (x : G) : ∃ u : P × K, u • (1:G) = x := by
      obtain ⟨p,k,hpk⟩ := h x
      refine ⟨(p,k),?_⟩
      change (p:G) * 1 * (k:G)⁻¹ = x
      rw [mul_one,hpk]
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := he x
    obtain ⟨b,rfl⟩ := he y
    exact ⟨b*a⁻¹,by rw [mul_smul,inv_smul_smul]⟩
  have hi : SMulInvariantMeasure (P × K) G μ := by
    constructor
    rintro ⟨p,k⟩ A hA
    change μ ((fun x => (p:G) * x) ⁻¹' ((fun y => y * (k:G)⁻¹) ⁻¹' A)) = μ A
    rw [measure_preimage_mul, ← Measure.map_apply
      (show Measurable (fun y : G => y * (k:G)⁻¹) by fun_prop) hA]
    exact congrArg (fun m : Measure G => m A) (compact_right_invariance μ hK k⁻¹)
  have hc (A : Set G) (hA : IsCompact A) :
      IsCompact ((fun u : P × K => u • (1:G)) ⁻¹' A) := by
    change IsCompact ((fun u : P × K => (u.1:G)*1*(u.2:G)⁻¹) ⁻¹' A)
    simp only [mul_one]
    exact leftRight_compact hP hK A hA
  obtain ⟨c,hc₁,hc₂,he⟩ := orbit_integral (ν.prod ρ) μ 1 hc
  refine ⟨c,hc₁,hc₂,fun f hf => ?_⟩
  have hm : Measurable (fun z : P × K => f ((z.1:G)*(z.2:G)⁻¹)) :=
    hf.comp (by fun_prop)
  rw [he f hf]
  change c * (∫⁻ z : P × K, f ((z.1:G)*1*(z.2:G)⁻¹) ∂ν.prod ρ) = _
  simp only [mul_one]
  rw [lintegral_prod _ hm.aemeasurable]

end LottTheorems.Simplex.Kim
end
