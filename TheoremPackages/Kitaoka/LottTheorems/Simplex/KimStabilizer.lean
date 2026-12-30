import LottTheorems.Simplex.KimParabolic
import LottTheorems.Simplex.KimSlices
import LottTheorems.Simplex.KimUnfold

/-! The integral over the space of lattices reduced to a single
integral over a quotient of the block upper triangular subgroup. -/
open MeasureTheory MeasureTheory.Measure Set SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {n r b : ℕ}

theorem preserves_span (u : IntegerSL n) (L : Submodule ℤ (Fin n → ℤ))
    (hu : L.map (Matrix.SpecialLinearGroup.toLin' u).toLinearMap = L) :
    integerCast n u ∈ parabolic (realSpan L) := by
  change realSpan L ≤ (realSpan L).comap (frame (integerCast n u)).toLinearMap
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  change frame (integerCast n u) (integerEmbedding n v) ∈ realSpan L
  rw [frame_integerCast_apply]
  refine Submodule.subset_span ⟨_,?_,rfl⟩
  exact hu ▸ (show (Matrix.SpecialLinearGroup.toLin' u) v ∈
    L.map (Matrix.SpecialLinearGroup.toLin' u).toLinearMap from ⟨v,hv,rfl⟩)

def lowerHom (F : KimFlags n r b) :
    kimStabilizer F →* parabolic (realSpan F.val.lower) :=
  ((integerCast n).comp (kimStabilizer F).subtype).codRestrict _ fun u =>
    preserves_span u.val _ (congrArg (fun G : KimFlags n r b => G.val.lower) u.property)

theorem window_left (F : KimFlags n r b) (H₁ H₂ : ℝ)
    (u : kimStabilizer F) (x : RealSL n) :
    integerCast n u.val * x ∈ kimWindow F H₁ H₂ ↔ x ∈ kimWindow F H₁ H₂ := by
  have h := kimWindow_move F H₁ H₂ u.val⁻¹
  rw [show kimMove u.val⁻¹ F = F from (u⁻¹).property, map_inv, inv_inv] at h
  exact Iff.symm (Set.ext_iff.mp h x)

theorem window_right (F : KimFlags n r b) (H₁ H₂ : ℝ)
    (k : rotation n) (x : RealSL n) :
    x * (k:RealSL n)⁻¹ ∈ kimWindow F H₁ H₂ ↔ x ∈ kimWindow F H₁ H₂ := by
  simp only [kimWindow, mem_ofPred_eq, height_right]

theorem flags_parabolic (F : KimFlags n r b) (hr : 0 < r) (hn : r < n)
    (ν : Measure (parabolic (realSpan F.val.lower))) [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      ∀ (D : Set (RealSL n)) (E : Set (parabolic (realSpan F.val.lower))),
      MeasurableSet D → KimDomain D → MeasurableSet E → transversal (lowerHom F) E →
      ∀ H₁ H₂ : ℝ, (∫⁻ x in D,
        transportedFlagCount (inverseFrame x).toContinuousLinearMap r b H₁ H₂
          ∂haarMeasure n) = c * ν ((Subtype.val ⁻¹' kimWindow F H₁ H₂) ∩ E) := by
  have hw : realSpan F.val.lower ≠ ⊤ := by
    intro h
    have hrank := (realSpan_rank_eq _).trans F.property.1
    rw [h,finrank_top] at hrank
    have hdim : Module.finrank ℝ (Ambient n) = n := finrank_euclideanSpace_fin
    exact hn.ne (hrank.symm.trans hdim)
  let _ : CompactSpace (rotation n) := isCompact_iff_compactSpace.mp (rotation_compact n)
  have : BorelSpace (rotation n) := inferInstanceAs (BorelSpace (Subtype (· ∈ rotation n)))
  let U : TopologicalSpace.PositiveCompacts (rotation n) := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure (Measure.haarMeasure U) := ⟨Measure.haarMeasure_self⟩
  obtain ⟨c,hc,ht,hs⟩ := compact_slices
    _ _ (parabolic_closed _) (rotation_compact n) (decomposition _ hw)
    (haarMeasure n) ν (Measure.haarMeasure U)
  refine ⟨c,hc,ht,?_⟩
  intro D E hd td he te H₁ H₂
  obtain ⟨Q,hq,tq,hu⟩ := kim_unfold hd td hr F
  rw [hu]
  exact hs (lowerHom F) Q E _ hq he (measurable_kimWindow _ _ _) tq te
    (window_left F H₁ H₂) (window_right F H₁ H₂)

end LottTheorems.Simplex.Kim
end
