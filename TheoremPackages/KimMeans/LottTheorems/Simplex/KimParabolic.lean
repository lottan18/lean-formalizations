import LottTheorems.Simplex.KimExtension

/-! The block upper triangular subgroup associated to a plane, and
the compact factorization of a unimodular frame relative to that plane. -/
open Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

def parabolic (W : Submodule ℝ (Ambient n)) : Subgroup (RealSL n) where
  carrier := {g | ∀ v ∈ W, frame g v ∈ W}
  one_mem' := by intro x hx; simpa using hx
  mul_mem' := by
    intro g h hg hh x hx
    rw [frame_mul, ContinuousLinearEquiv.trans_apply]
    exact hg _ (hh _ hx)
  inv_mem' := by
    intro g hg v hv
    have he : W.map (frame g).toLinearMap = W := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro _ ⟨x,hx,rfl⟩
        exact hg _ hx
      · exact ((frame g).toLinearEquiv.finrank_map_eq W).ge
    obtain ⟨x,hx,hxv⟩ := (show v ∈ W.map (frame g).toLinearMap from he.symm ▸ hv)
    change frame g x = v at hxv
    rw [frame_inv, ← hxv, ContinuousLinearEquiv.symm_apply_apply]
    exact hx

theorem parabolic_closed (W : Submodule ℝ (Ambient n)) :
    IsClosed (parabolic W : Set (RealSL n)) := by
  change IsClosed {g : RealSL n | ∀ v ∈ W, frame g v ∈ W}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    W.closed_of_finiteDimensional.preimage (frame_continuous.clm_apply (continuous_const (y := v)))

theorem decomposition (W : Submodule ℝ (Ambient n)) (hW : W ≠ ⊤) (x : RealSL n) :
    ∃ p : parabolic W, ∃ k : rotation n, (p:RealSL n) * (k:RealSL n)⁻¹ = x := by
  let V := W.map (frame x).symm.toLinearMap
  have hd : finrank ℝ V = finrank ℝ W := (frame x).symm.toLinearEquiv.finrank_map_eq W
  let L : W ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ W).repr.trans
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr.symm
  obtain ⟨k,hk⟩ := exists_rotation hW (V.subtypeₗᵢ.comp L.toLinearIsometry)
  have hp : x * k.val ∈ parabolic W := by
    intro v hv
    let w : W := ⟨v,hv⟩
    have he : frame k.val v = (L w).val := hk w
    rw [frame_mul, ContinuousLinearEquiv.trans_apply, he]
    obtain ⟨u,hu,heu⟩ := (L w).property
    change (frame x).symm u = (L w).val at heu
    rw [← heu, ContinuousLinearEquiv.apply_symm_apply]
    exact hu
  exact ⟨⟨_,hp⟩,k,mul_inv_cancel_right x _⟩

theorem parabolic_formula (W : Submodule ℝ (Ambient n)) (hW : W ≠ ⊤)
    (μ : Measure (RealSL n)) [μ.IsHaarMeasure]
    (ν : Measure (parabolic W)) [ν.IsHaarMeasure]
    (ρ : Measure (rotation n)) [ρ.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ f : RealSL n → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = c * ∫⁻ p, ∫⁻ k, f ((p:RealSL n) * (k:RealSL n)⁻¹) ∂ρ ∂ν :=
  compact_parabolic_formula _ _ (parabolic_closed W) (rotation_compact n) (decomposition W hW) μ ν ρ

end LottTheorems.Simplex.Kim
end
