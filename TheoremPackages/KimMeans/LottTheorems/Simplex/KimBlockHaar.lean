import LottTheorems.Simplex.KimBlockChart

/-! Integration on the parabolic. Translation of the shear coordinate
preserves its Lebesgue measure for each fixed pair of diagonal blocks. -/
open MeasureTheory MeasureTheory.Measure Matrix SimplexDensity.UnimodularSpace
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

theorem chart_haar {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure X) [IsFiniteMeasureOnCompacts m] [IsOpenPosMeasure m]
    (e : X ≃ₜ G) (h : ∀ g : G, ∃ T : X → X, MeasurePreserving T m m ∧
      ∀ x : X, e (T x) = g * e x) :
    IsHaarMeasure (m.map e) where
  toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map m e
  toIsMulLeftInvariant := by
    constructor
    intro g
    obtain ⟨T,hT,ht⟩ := h g
    rw [Measure.map_map (show Measurable (fun x : G => g * x) from (continuous_const.mul continuous_id).measurable) e.continuous.measurable,
      show (g * ·) ∘ e = e ∘ T from funext fun x => (ht x).symm,
      ← Measure.map_map e.continuous.measurable hT.measurable,hT.map_eq]

variable {X : Type} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

def parabolicChart (e : X ≃ₜ BlockPair r s) : X × Block r s ≃ₜ P r s :=
  (e.prodCongr (Homeomorph.refl _)).trans (blockChart r s)

def leftPair (p : P r s) (a : BlockPair r s) : BlockPair r s :=
  ⟨(tl p * a.val.1,br p * a.val.2),by
    rw [Matrix.det_mul,Matrix.det_mul,mul_mul_mul_comm,block_det,a.property,one_mul]⟩

theorem parabolic_haar (e : X ≃ₜ BlockPair r s) (m : Measure X)
    [IsFiniteMeasureOnCompacts m] [IsOpenPosMeasure m]
    (h : ∀ p : P r s, MeasurePreserving (fun x => e.symm (leftPair p (e x))) m m) :
    IsHaarMeasure ((m.prod (blockVolume r s)).map (parabolicChart e)) := by
  have : BorelSpace (P r s) := inferInstanceAs (BorelSpace (Subtype (· ∈ P r s)))
  apply chart_haar
  intro p
  have ha : Measurable (fun x => (e x).val.1) := e.continuous.subtype_val.fst.measurable
  have hd : Measurable (fun x => (e x).val.2) := e.continuous.subtype_val.snd.measurable
  have hv : Measurable (fun x => (e x).val.1⁻¹ * shear p * (e x).val.2) :=
    measurable_block_mul (measurable_block_mul (measurable_block_inv ha) measurable_const) hd
  refine ⟨_,unipotent_shear_preserving (h p) hv,?_⟩
  rintro ⟨x,u⟩
  change assemble (e (e.symm (leftPair p (e x))), u + (e x).val.1⁻¹ * shear p * (e x).val.2)
      = p * assemble (e x,u)
  rw [e.apply_symm_apply]
  apply (blockChart r s).symm.injective
  apply Prod.ext
  · change pairOf (assemble _) = pairOf (p * assemble (e x,u))
    rw [pairOf_assemble]
    apply Subtype.ext
    simp only [pairOf,leftPair,(blocks_mul p _).1,(blocks_mul p _).2.2,assemble,tl_block,br_block]
  · change shear (assemble _) = shear (p * assemble (e x,u))
    rw [shear_assemble,shear_mul,shear_assemble]
    simp only [assemble,tl_block,br_block]

end LottTheorems.Simplex.Kim
end
