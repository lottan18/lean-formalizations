import LottTheorems.Simplex.DirectShortest

/-! Reduction inside a block by nearest-integer subtraction. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

theorem direct_projection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (x w : E) (hw : w ∈ W) :
    ‖Wᗮ.orthogonalProjectionOnto x‖ ≤ ‖x-w‖ := by
  have he : Wᗮ.orthogonalProjectionOnto w = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by rwa [Submodule.orthogonal_orthogonal])
  simpa only [map_sub,he,sub_zero] using Wᗮ.norm_orthogonalProjectionOnto_apply_le (x-w)

theorem direct_perp_round {n : ℕ} (L : DirectLattice n) (x y : Fin n → ℤ) :
    ∃ m : ℤ, ‖directPerp L (y - m • x)‖ ≤
      ‖directPerp (directAdjoin L x) y‖ + 1/2 * ‖directPerp L x‖ := by
  let W := realSpan L
  let U := realSpan (directAdjoin L x)
  let X := integerEmbedding n x
  let Y := integerEmbedding n y
  have h : U.starProjection Y ∈ W ⊔ Submodule.span ℝ {X} := by
    rw [show W ⊔ Submodule.span ℝ {X} = U from (directAdjoin_span L x).symm]
    exact U.starProjection_apply_mem _
  obtain ⟨w,hw,u,hu,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hu
  let m := round t
  let p := W.starProjection X
  have hp := W.starProjection_apply_mem X
  refine ⟨m,?_⟩
  have he' : integerEmbedding n (y-m • x) - (w + (t-(m:ℝ)) • p) =
      (Y-U.starProjection Y) + (t-(m:ℝ)) • (X-p) := by
    rw [map_sub,map_smul,← he,← Int.cast_smul_eq_zsmul ℝ]
    dsimp only [Y,X]
    module
  refine (direct_projection_le W _ _ (W.add_mem hw (W.smul_mem (t-(m:ℝ)) hp))).trans ?_
  rw [he']
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h₂ := mul_le_mul_of_nonneg_right (abs_sub_round t) (norm_nonneg (X-p))
  rw [directPerp,directPerp,Submodule.orthogonalProjectionOnto_orthogonal,
    Submodule.orthogonalProjectionOnto_orthogonal]
  exact add_le_add le_rfl h₂

theorem direct_shortest_ratio {n : ℕ} {L U V P : DirectLattice n}
    (hup : U ≤ P) (hvp : V ≤ P) (hs : DirectStep L U) (ht : DirectStep U V)
    (hshort : ∀ z ∈ P, integerEmbedding n z ∉ realSpan L →
        latticeDet U ≤ latticeDet L * ‖directPerp L z‖) :
    latticeDet U ^ 2 ≤ 2 * latticeDet L * latticeDet V := by
  obtain ⟨x,hx,hxn⟩ := hs
  obtain ⟨y,hy,hyn⟩ := ht
  change U = directAdjoin L x at hx
  change V = directAdjoin U y at hy
  have hxm : x ∈ U := hx.symm ▸ (show x ∈ directAdjoin L x from
    (le_sup_right : Submodule.span ℤ {x} ≤ directAdjoin L x) (Submodule.mem_span_singleton_self _))
  have hym : y ∈ V := hy.symm ▸ (show y ∈ directAdjoin U y from
    (le_sup_right : Submodule.span ℤ {y} ≤ directAdjoin U y) (Submodule.mem_span_singleton_self _))
  obtain ⟨m,hm⟩ := direct_perp_round L x y
  rw [← hx] at hm
  have hz : integerEmbedding n (y-m • x) ∉ realSpan L := by
    intro h
    apply hyn
    have hle : L ≤ U := by rw [hx]; exact le_sup_left
    have h₁ := realSpan_mono hle h
    have h₂ : integerEmbedding n (m • x) ∈ realSpan U :=
      Submodule.subset_span ⟨_,U.smul_mem m hxm,rfl⟩
    simpa only [map_sub,sub_add_cancel] using (realSpan U).add_mem h₁ h₂
  have hdet : latticeDet U = latticeDet L * ‖directPerp L x‖ := hx ▸ directAdjoin_det _ _ hxn
  have hdet' : latticeDet V = latticeDet U * ‖directPerp U y‖ := hy ▸ directAdjoin_det _ _ hyn
  have h₀ := hshort _ (P.sub_mem (hvp hym) (P.smul_mem _ (hup hxm))) hz
  rw [hdet] at h₀
  have h₁ := le_of_mul_le_mul_left h₀ (latticeDet_pos L)
  have h₂ : ‖directPerp L x‖ ≤ 2 * ‖directPerp U y‖ := by linarith
  have h₃ : latticeDet U ≤ 2 * latticeDet L * ‖directPerp U y‖ := by
    rw [hdet]
    linarith only [mul_le_mul_of_nonneg_left h₂ (latticeDet_nonneg L)]
  rw [hdet']
  linarith only [mul_le_mul_of_nonneg_left h₃ (latticeDet_nonneg U)]

def DirectRun {n : ℕ} (a b : ℕ) (F : ℕ → DirectLattice n) : Prop :=
  (∀ i, a ≤ i → i ≤ b → finrank ℤ (F i) = i ∧ F i ≤ F b) ∧
  (∀ i, a ≤ i → i < b → DirectStep (F i) (F (i+1))) ∧
  (∀ i, a ≤ i → i+2 ≤ b →
    latticeDet (F (i+1)) ^ 2 ≤ 2 * latticeDet (F i) * latticeDet (F (i+2)))

theorem direct_run {n : ℕ} {L P : DirectLattice n} {a b : ℕ} (hab : a ≤ b)
    (hl : IsPrimitive L) (hp : IsPrimitive P) (hle : L ≤ P)
    (ha : finrank ℤ L = a) (hb : finrank ℤ P = b) :
    ∃ F : ℕ → DirectLattice n, F a = L ∧ F b = P ∧ DirectRun a b F := by
  induction hab using Nat.decreasingInduction generalizing L with
  | self =>
    have he := directPrimitive_rank_eq hl hp hle (ha.trans hb.symm)
    exact ⟨fun _ => P, he.symm, rfl, fun i h h' => ⟨by dsimp; omega,le_rfl⟩,
      fun i h h' => by omega,fun i h h' => by omega⟩
  | of_succ a hab ih =>
    obtain ⟨U,hlu,hup,hu,hur,hs,hs'⟩ := direct_shortest hl hp hle (by omega)
    obtain ⟨F,hf,hb',hf₁,hf₂,hf₃⟩ := ih hu hup (by omega)
    let G (i : ℕ) := if i=a then L else F i
    have hg (i : ℕ) (hi : a < i) : G i = F i := if_neg (by omega)
    have hg₀ : G a = L := if_pos rfl
    have hg₁ : G (a+1) = U := (hg _ (by omega)).trans hf
    have hgb : G b = P := (hg _ (by omega)).trans hb'
    refine ⟨G,hg₀,hgb,?_,?_,?_⟩
    · intro i hi hj
      rcases hi.eq_or_lt with rfl|h
      · rw [hg₀,hgb]
        exact ⟨ha,hle⟩
      · rw [hg i h,hg b (by omega)]
        exact hf₁ i h hj
    · intro i hi hj
      rcases hi.eq_or_lt with rfl|h
      · rw [hg₀,hg₁]
        exact hs
      · rw [hg i h,hg (i+1) (by omega)]
        exact hf₂ i h hj
    · intro i hi hj
      rcases hi.eq_or_lt with rfl|h
      · rw [hg₀,hg₁,hg (a+2) (by omega)]
        refine direct_shortest_ratio hup ?_ hs ?_ hs'
        · rw [← hb']; exact (hf₁ _ (by omega) hj).2
        · rw [← hf]; exact hf₂ _ (by omega) (by omega)
      · rw [hg i h,hg (i+1) (by omega),hg (i+2) (by omega)]
        exact hf₃ i h hj

end
end LottTheorems.Simplex
