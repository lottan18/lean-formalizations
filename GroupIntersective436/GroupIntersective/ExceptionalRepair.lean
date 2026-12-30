import GroupIntersective.Major

/-! Separate repair of the invocation of §6 after (9.7).
This module is deliberately outside the paper import graph. -/
noncomputable section
open Real Polynomial Finset GroupIntersective.Sieve
namespace GroupIntersective.Extras

theorem exceptional_product {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ExceptionalProduct hi := by
  obtain ⟨B,hB,hprod⟩ := equation_7_1 hi hk
  refine ⟨(B:ℝ)^2,by positivity,?_⟩
  intro ℓ hℓ s hs
  let f := auxiliary hi ℓ
  have hd : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  have hb : ∏ p ∈ s, (p:ℝ)^(gamma f p-1) ≤ B := by
    exact_mod_cast hprod ℓ hℓ s (fun p hp => (hs p hp).1)
  have hu := pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) hb 2
  rw [← prod_pow] at hu
  refine le_trans (prod_le_prod₀ (fun p hp =>
    (inv_pos.mpr (localFactor_pos hd (hs p hp).1)).le) ?_) hu
  intro p hp
  obtain ⟨hpr,hg⟩ := hs p hp
  rw [← pow_mul]
  apply le_trans ((inv_le_iff_one_le_mul₀ (localFactor_pos hd hpr)).mpr (localFactor_lower hd hpr))
  exact pow_le_pow_right₀ (by exact_mod_cast hpr.one_le) (by unfold f; omega)

theorem lemma_9_1 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hA : FundamentalLemma)
    (hB : Theorem_B_i hi) : Lemma_9_1 hi w :=
  lemma_9_1_of_exceptional hi hk hs hw hA hB (exceptional_product hi hk)

end GroupIntersective.Extras
