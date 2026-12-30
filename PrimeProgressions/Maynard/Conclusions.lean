import Progressions.TwinRelative
import Maynard.General
import Maynard.Fifty
import PrimeGapsCert.Gap246.Witness
import Solution

/-! Polynomial progressions in the generalized twin primes
Andrew Lott and Nagendar Reddy Ponagandla, arXiv:2505.17375v2.

Theorem B is proved separately using the Maynard weights. Section 7
uses Theorem B only through (1.1). See Progressions.TwinProof for the
transference argument, including its absolute-density version.
All inputs to the results below are discharged here. -/
open Finset Filter
noncomputable section
namespace Progressions.Twins

/-- Theorem B, with all sufficiently large tuple lengths allowed. -/
theorem theorem_B (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ H : Finset ℕ, H.card = k → Admissible H →
      ∃ ε : ℝ, 0 < ε ∧ Count H m ε :=
  count_all BombieriVinogradov.bombieriVinogradov m

/-- Theorem 1 and Corollary 1.1 with the choice of tuple and exponent
in Theorem B. The exponent is chosen before the polynomials and density. -/
theorem generalized_twins (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ H : Finset ℕ, H.card = k → Admissible H →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Conclusions H m ε := by
  filter_upwards [theorem_B m] with k hk
  intro H hc ha
  obtain ⟨ε₀,he,h⟩ := hk H hc ha
  exact ⟨ε₀,he,fun _ h₁ h₂ => conclusions ha h₁ (h.lower_exponent h₂)⟩

/-- Theorem B for m=1 and the length 50 used for Corollary 1.2. -/
theorem fifty (H : Finset ℕ) (hc : H.card = 50) (ha : Admissible H) :
    ∃ ε : ℝ, 0 < ε ∧ Count H 1 ε :=
  count50 BombieriVinogradov.bombieriVinogradov PrimeGaps.existsEpsCert50 ha hc

/-- The same exponent supplies both the count and the progression
conclusions for the concrete tuple of diameter 246. -/
theorem engelsma_progressions : ∃ ε : ℝ, 0 < ε ∧ Conclusions engelsma50 1 ε := by
  obtain ⟨ε,he,h⟩ := fifty _ engelsma50_card engelsma50_admissible
  exact ⟨ε,he,conclusions engelsma50_admissible he h⟩

/-- Corollary 1.2. One positive gap b ≤ 246 works for every polynomial
family. Neither a prime-distribution assumption nor a numerical
certificate is an argument of this theorem. -/
theorem gap_246 : GapConclusion := by
  obtain ⟨ε,he,h⟩ := engelsma_progressions
  exact gap_from_count he h.1

end Progressions.Twins
