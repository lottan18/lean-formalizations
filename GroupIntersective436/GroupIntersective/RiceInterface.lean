import GroupIntersective.Minor

/-! The precise conclusion of Lemma 8.3 used in Section 10.
The direct minor-arc proof and the deduction through Theorem B(ii)
give the same input at this point. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

def MinorEstimate {h : ℤ[X]} (hi : IsIntersective h) (w : ℝ → ℝ) : Prop :=
    ∃ D : ℝ, 0 < D ∧ ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y δ θ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      let f := auxiliary hi ℓ
      let k := h.natDegree
      let K := (2^k:ℕ)
      let U := sieveCutoff X
      0 < Y → evalR f Y = X → 0 < δ → δ < 1 →
      D*(logWeight k X * exp (-F ε X)) ≤ δ/J f U →
      δ*X ≤ ‖weightHat w f U X Y θ‖ →
      ∃ (q : ℕ) (a : ℤ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
        (q:ℝ) ≤ X^η / δ^K ∧ |q*θ-a| ≤ X^η / (X*δ^(K+k))

end GroupIntersective
