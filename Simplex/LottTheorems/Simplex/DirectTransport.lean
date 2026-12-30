import LottTheorems.Simplex.DirectVolume
import LottTheorems.Simplex.DirectFrame

/-! Expansion of a complete chain by integral frames. The image chain can
be counted by the tube estimate as soon as each projected length is at least one. -/
namespace LottTheorems.Simplex.DirectFrame
open SimplexDensity.LatticeGeometry Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
variable {n M : ℕ} (A : DirectFrame n M)

theorem ginj (hm : 1 ≤ M) : Function.Injective A.g := by
  intro x y h
  have h₀ := A.lo (x-y)
  rw [map_sub,h,sub_self,norm_zero] at h₀
  by_contra! hne
  exact not_lt_of_ge h₀ (mul_pos (by exact_mod_cast hm) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

theorem zinj (hm : 1 ≤ M) : Function.Injective A.z := by
  intro x y h
  apply integerEmbedding_injective n
  apply A.ginj hm
  rw [← A.hz,← A.hz,h]

theorem map_span (L : DirectLattice n) :
    realSpan (L.map A.z) = (realSpan L).map A.g := by
  unfold realSpan
  rw [Submodule.map_span,Submodule.map_coe,Set.image_image,Set.image_image]
  simp only [A.hz]

theorem map_adjoin (L : DirectLattice n) (x : Fin n → ℤ) :
    (directAdjoin L x).map A.z = directAdjoin (L.map A.z) (A.z x) := by
  rw [directAdjoin,directAdjoin,Submodule.map_sup,Submodule.map_span,Set.image_singleton]

theorem map_outside (hm : 1 ≤ M) {L : DirectLattice n} {x : Fin n → ℤ}
    (hx : integerEmbedding n x ∉ realSpan L) :
    integerEmbedding n (A.z x) ∉ realSpan (L.map A.z) := by
  rw [A.map_span,A.hz]
  rintro ⟨w,hw,he⟩
  exact hx (A.ginj hm he ▸ hw)

theorem projected_lower (L : DirectLattice n) (x : Fin n → ℤ) :
    (M:ℝ)*‖directPerp L x‖ ≤ ‖directPerp (L.map A.z) (A.z x)‖ := by
  let W := realSpan (L.map A.z)
  have h : W.starProjection (integerEmbedding n (A.z x)) ∈ (realSpan L).map A.g := by
    rw [← A.map_span]
    exact W.starProjection_apply_mem _
  obtain ⟨w,hw,he⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_left (direct_projection_le _ _ _ hw) (Nat.cast_nonneg M))
    ((A.lo (integerEmbedding n x - w)).trans_eq ?_)
  rw [map_sub,← A.hz,he]
  unfold directPerp
  rw [Submodule.orthogonalProjectionOnto_orthogonal]
  rfl

theorem projected_upper (L : DirectLattice n) (x : Fin n → ℤ) :
    ‖directPerp (L.map A.z) (A.z x)‖ ≤ (directFrameConstant n * M)*‖directPerp L x‖ := by
  let w := (realSpan L).starProjection (integerEmbedding n x)
  have h : A.g w ∈ realSpan (L.map A.z) := by
    rw [A.map_span]
    exact ⟨w,(realSpan L).starProjection_apply_mem _,rfl⟩
  refine (direct_projection_le _ _ _ h).trans ?_
  rw [A.hz,← map_sub]
  refine (A.hi _).trans_eq ?_
  unfold directPerp
  rw [Submodule.orthogonalProjectionOnto_orthogonal]
  rfl

theorem map_step (hm : 1 ≤ M) {L U : DirectLattice n}
    (hs : DirectStep L U) (hl : latticeDet L ≤ (M:ℝ)) :
    DirectStep (L.map A.z) (U.map A.z) ∧
      latticeDet (L.map A.z) ≤ latticeDet (U.map A.z) := by
  obtain ⟨x,hx,hxn⟩ := hs
  change U = directAdjoin L x at hx
  rw [hx,A.map_adjoin]
  refine ⟨⟨A.z x,rfl,A.map_outside hm hxn⟩,?_⟩
  have h := latticeDet_ge_one (directAdjoin L x)
  rw [directAdjoin_det L x hxn] at h
  rw [directAdjoin_det _ _ (A.map_outside hm hxn)]
  apply le_mul_of_one_le_right (latticeDet_nonneg _)
  exact (h.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))).trans (A.projected_lower L x)

theorem chain_bound (hm : 1 ≤ M) {F : ℕ → DirectLattice n} (h₀ : F 0 = ⊥)
    (hs : ∀ i < n, DirectStep (F i) (F (i+1))) (i : ℕ) (hi : i ≤ n) :
    latticeDet ((F i).map A.z) ≤ (directFrameConstant n * M)^i * latticeDet (F i) := by
  induction i with
  | zero => simp [h₀]
  | succ i ih =>
    obtain ⟨x,hx,hxn⟩ := hs i hi
    change F (i+1) = directAdjoin (F i) x at hx
    rw [hx,A.map_adjoin,directAdjoin_det _ _ (A.map_outside hm hxn),directAdjoin_det _ _ hxn]
    have hb : 0 ≤ directFrameConstant n := zero_le_one.trans (directFrameConstant_one _)
    refine (mul_le_mul (ih (by omega)) (A.projected_upper _ _) (norm_nonneg _)
      (mul_nonneg (by positivity) (latticeDet_nonneg _))).trans_eq ?_
    rw [pow_succ]
    ring

theorem chain_admissible (hm : 1 ≤ M) {F : ℕ → DirectLattice n} (h₀ : F 0 = ⊥)
    (hr : ∀ i ≤ n, finrank ℤ (F i) = i)
    (hs : ∀ i < n, DirectStep (F i) (F (i+1))) (hu : ∀ i < n, latticeDet (F i) ≤ M) :
    DirectAdmissible n (fun i => (F i).map A.z) := by
  refine ⟨by simp [h₀],?_,fun i hi => A.map_step hm (hs i hi) (hu i hi)⟩
  intro i hi
  exact (Submodule.equivMapOfInjective A.z (A.zinj hm) (F i)).finrank_eq.symm.trans (hr i hi)

end
end LottTheorems.Simplex.DirectFrame
