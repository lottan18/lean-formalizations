import LottTheorems.Simplex.KimHomogeneous

/-! Compact rotations on the right of a left Haar space preserve measure.
A compact neighbourhood saturated by the rotations is a finite positive
test set for this assertion. -/
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal Pointwise
noncomputable section
namespace LottTheorems.Simplex.Kim

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem compact_right_invariance {K : Subgroup G} (hK : IsCompact (K : Set G)) (k : K) :
    Measure.map (fun g => g * (k:G)) μ = μ := by
  obtain ⟨U,hU,h₁⟩ := exists_compact_mem_nhds (1:G)
  let A := U * (K:Set G)
  have hc : IsCompact A := hU.mul hK
  have hA : 0 < μ A := (measure_pos_of_mem_nhds μ h₁).trans_le (measure_mono
    fun x hx => ⟨x,hx,1,K.one_mem,mul_one _⟩)
  have he : (fun g => g * (k:G)) ⁻¹' A = A := by
    ext x
    change x * (k:G) ∈ U * (K:Set G) ↔ x ∈ U * (K:Set G)
    constructor
    · rintro ⟨u,hu,v,hv,he⟩
      refine ⟨u,hu,v * (k:G)⁻¹,K.mul_mem hv (K.inv_mem k.property),?_⟩
      change u*v = x*(k:G) at he
      change u * (v*(k:G)⁻¹) = x
      rw [← mul_assoc,he,mul_inv_cancel_right]
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact ⟨u,hu,v*(k:G),K.mul_mem hv k.property,(mul_assoc _ _ _).symm⟩
  have hn : modularCharacterFun (k:G) = 1 := by
    have h := congrArg (fun ν : Measure G => ν A) (map_right_mul_eq_modularCharacterFun_smul μ (k:G))
    change (Measure.map (fun g => g * (k:G)) μ) A = (modularCharacterFun (k:G) • μ) A at h
    rw [Measure.map_apply (show Measurable (fun y : G => y * (k:G)) by fun_prop) hc.measurableSet, he,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    apply ENNReal.coe_injective
    apply (ENNReal.mul_left_inj hA.ne' hc.measure_lt_top.ne).mp
    rw [ENNReal.coe_one,one_mul,h.symm]
  rw [map_right_mul_eq_modularCharacterFun_smul,hn,one_smul]

@[instance_reducible] def leftRight (P K : Subgroup G) : MulAction (P × K) G where
  smul h x := (h.1:G) * x * (h.2:G)⁻¹
  one_smul x := by change (1:G)*x*1⁻¹ = x; simp
  mul_smul u v x := by
    change ((u.1:G)*v.1)*x*((u.2:G)*v.2)⁻¹ =
      (u.1:G)*((v.1:G)*x*(v.2:G)⁻¹)*(u.2:G)⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem leftRight_compact {P K : Subgroup G} (hP : IsClosed (P:Set G)) (hK : IsCompact (K:Set G))
    (A : Set G) (hA : IsCompact A) :
    IsCompact ((fun h : P × K => (h.1:G) * (h.2:G)⁻¹) ⁻¹' A) := by
  have hp : IsCompact ((Subtype.val : P → G) ⁻¹' (A * (K:Set G))) :=
    hP.isClosedEmbedding_subtypeVal.isCompact_preimage (hA.mul hK)
  have hk : IsCompact (univ : Set K) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact isCompact_univ
  have hcont : Continuous (fun h : P × K => (h.1:G) * (h.2:G)⁻¹) :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd).inv
  apply (hp.prod hk).of_isClosed_subset (hA.isClosed.preimage hcont)
  rintro ⟨p,k⟩ h
  exact ⟨⟨_,h,_,k.property,inv_mul_cancel_right (p:G) (k:G)⟩,mem_univ _⟩

end LottTheorems.Simplex.Kim
end
