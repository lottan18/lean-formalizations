import LottTheorems.Simplex.DirectLine

/-! Extending a two-step flag to a complete flag with controlled prefix heights. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

theorem direct_top_det (n : ℕ) : latticeDet (⊤ : DirectLattice n) = 1 := by
  let b := Pi.basisFun ℤ (Fin n)
  have he := latticeDet_sq_span_independent b b.linearIndependent
  rw [b.span_eq,gram_integerBasis_det_one] at he
  exact (sq_eq_sq₀ (latticeDet_nonneg _) zero_le_one).mp (by simpa using he)

theorem direct_bot_det (n : ℕ) : latticeDet (⊥ : DirectLattice n) = 1 := by
  let b := Module.finBasis ℤ (⊥ : DirectLattice n)
  have he := latticeDet_sq_eq_basis_gram _ b
  rw [Matrix.det_eq_one_of_card_eq_zero (by simp)] at he
  exact (sq_eq_sq₀ (latticeDet_nonneg _) zero_le_one).mp (by simpa using he)

theorem direct_top_primitive (n : ℕ) : IsPrimitive (⊤ : DirectLattice n) := by
  apply le_antisymm _ le_top
  intro x h
  exact Submodule.subset_span ⟨x,h,rfl⟩

theorem direct_bot_primitive (n : ℕ) : IsPrimitive (⊥ : DirectLattice n) := by
  apply le_antisymm bot_le
  intro x hx
  have h : integerEmbedding n x = 0 := by
    change integerEmbedding n x ∈ realSpan (⊥ : DirectLattice n) at hx
    simpa [realSpan] using hx
  exact (integerEmbedding_injective n) (by rwa [map_zero])

def directCap (r s n : ℕ) (H J : ℝ) (i : ℕ) : ℝ :=
  Real.exp ((n:ℝ)^2 + max 0 (directProfile r s n (Real.log H) (Real.log J) i))

theorem directCap_one (r s n : ℕ) (H J : ℝ) (i : ℕ) : 1 ≤ directCap r s n H J i :=
  Real.one_le_exp_iff.mpr (add_nonneg (sq_nonneg _) (le_max_left _ _))

theorem direct_complete {r s n : ℕ} {H J : ℝ} (hr : 0 < r) (hs : r < s) (hn : s < n)
    (p : BoundedPrimitiveFlags n r s H J) :
    ∃ F : ℕ → DirectLattice n, F 0 = ⊥ ∧ F r = p.val.lower ∧ F s = p.val.upper ∧ F n = ⊤ ∧
      (∀ i ≤ n, finrank ℤ (F i) = i) ∧ (∀ i < n, DirectStep (F i) (F (i+1))) ∧
      (∀ i < n, latticeDet (F i) ≤ directCap r s n H J i) := by
  obtain ⟨hlr,hur,hlh,huj⟩ := p.property
  have hl := p.val.lower_primitive
  have hu := p.val.upper_primitive
  have htop : finrank ℤ (⊤ : DirectLattice n) = n := by simp
  obtain ⟨f,hf,hfr,h₁⟩ := direct_run hr.le (direct_bot_primitive n) hl bot_le (by simp) hlr
  obtain ⟨g,hgr,hgs,h₂⟩ := direct_run hs.le hl hu p.val.inclusion hlr hur
  obtain ⟨h,hhs,hhn,h₃⟩ := direct_run hn.le hu (direct_top_primitive n) le_top hur htop
  let F i := if i < r then f i else if i < s then g i else h i
  have hF₁ (i) (hi : i ≤ r) : F i = f i := by
    rcases hi.eq_or_lt with e|e
    · simp [F,e,hs,hfr,hgr]
    · simp [F,e]
  have hF₂ (i) (hi : r ≤ i) (hj : i ≤ s) : F i = g i := by
    rcases hj.eq_or_lt with e|e
    · simp [F,e,hs.not_gt,hgs,hhs]
    · simp [F,hi.not_gt,e]
  have hF₃ (i) (hi : s ≤ i) : F i = h i := by simp [F,hi.not_gt,(hs.le.trans hi).not_gt]
  refine ⟨F,(hF₁ 0 hr.le).trans hf,(hF₁ r le_rfl).trans hfr,(hF₃ s le_rfl).trans hhs,
    (hF₃ n hn.le).trans hhn,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < r
    · rw [hF₁ _ h.le]; exact (h₁.1 i (Nat.zero_le _) h.le).1
    by_cases hj : i < s
    · rw [hF₂ _ (by omega) hj.le]; exact (h₂.1 i (by omega) hj.le).1
    rw [hF₃ _ (by omega)]; exact (h₃.1 i (by omega) hi).1
  · intro i hi
    by_cases h : i < r
    · rw [hF₁ _ h.le,hF₁ _ h]; exact h₁.2.1 i (Nat.zero_le _) h
    by_cases hj : i < s
    · rw [hF₂ _ (by omega) hj.le,hF₂ _ (by omega) hj]; exact h₂.2.1 i (by omega) hj
    rw [hF₃ _ (by omega),hF₃ _ (by omega)]; exact h₃.2.1 i (by omega) hi
  · intro i hi
    have hL := Real.log_le_log (latticeDet_pos _) hlh
    have hU := Real.log_le_log (latticeDet_pos _) huj
    apply (Real.log_le_iff_le_exp (latticeDet_pos _)).mp
    refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
    unfold directProfile
    by_cases h : i < r
    · rw [hF₁ _ h.le,if_pos h]
      exact direct_line_bound hr (by omega) h₁ (by simp [hf,direct_bot_det])
        (by rw [hfr];exact hL) (Nat.zero_le _) h.le
    rw [if_neg h]
    by_cases hj : i < s
    · rw [hF₂ _ (by omega) hj.le,if_pos hj]
      exact direct_line_bound hs hn.le h₂ (by rw [hgr];exact hL) (by rw [hgs];exact hU)
        (by omega) hj.le
    rw [hF₃ _ (by omega),if_neg hj]
    exact direct_line_bound hn le_rfl h₃ (by rw [hhs];exact hU)
      (by simp [hhn,direct_top_det]) (by omega) hi.le

end
end LottTheorems.Simplex
