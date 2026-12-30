import GroupIntersective.SectionTwelve
import GroupIntersective.RiceMinor
import GroupIntersective.BumpDecay

/-! # Assembly of the local estimates

Section 8 uses Lemma 8.3 directly. Section 9 continues to use the
complete-sum estimate in Lemma 7.4. Both sections use the same weight
and the same fundamental lemma. -/
noncomputable section
open Polynomial
namespace GroupIntersective

theorem theorem_1_1_of_complete
    (hB : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      Theorem_B_i hi) : Theorem_1_1 := by
  apply theorem_1_1_of_proposition_5_1
  intro g hg hk hs ε he
  obtain ⟨w,hw⟩ := lemma_8_1
  exact proposition_5_1_of_mass
    (lemma_10_1_of_minor hg hk hs hw lemma_5_4 Sieve.fundamentalLemma
      (Rice.lemma_8_3 hg hk hs hw)
      (Extras.lemma_9_1 hg hk hs hw Sieve.fundamentalLemma (hB g hg hk hs))) he

end GroupIntersective
