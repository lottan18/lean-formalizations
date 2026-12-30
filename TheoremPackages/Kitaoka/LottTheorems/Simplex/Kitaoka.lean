import LottTheorems.Simplex.CountLower
import LottTheorems.Simplex.KitaokaAsymptotic

namespace LottTheorems.Simplex
open Filter

/-- Specialization of the two classical estimates to the actual Gram representation count.
The main-term lower bound includes the local-representability requirement of Theorem B. -/
theorem kitaokaLowerBound_of_asymptotic {k d : ℕ} (Δ : Fin (k+1) → Point d)
    (hd : 2*k+3 ≤ d) (main : ℕ → ℝ) (b E : ℝ) (hb : 0 < b)
    (hlower : ∀ᶠ n : ℕ in atTop, b*(n:ℝ)^(((k*(d-(k+1)):ℕ):ℝ)/2) ≤ main n)
    (herror : ∀ᶠ n : ℕ in atTop,
      |(gramRepresentationCount (anchoredRows Δ) n:ℝ)-main n| ≤
      E*(n:ℝ)^(((k:ℝ)+1-(d:ℝ)/2)/2)*(n:ℝ)^(((k*(d-(k+1)):ℕ):ℝ)/2)) :
    KitaokaLowerBound Δ := by
  refine ⟨b/2, by linarith, ?_⟩
  exact eventually_atTop.1 (eventually_representation_lower hd _ main _ b E hb hlower herror)

end LottTheorems.Simplex
