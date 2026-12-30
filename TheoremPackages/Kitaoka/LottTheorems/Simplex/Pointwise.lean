import LottTheorems.Simplex.MatrixReduction
import LottTheorems.Simplex.KimMean
import LottTheorems.Simplex.GramPointwise

namespace LottTheorems.Simplex

/-- Pointwise lower bound for every sufficiently large integral multiple
of the anchored Gram matrix, in the dimension range of Theorem 1.1. -/
theorem kitaokaLowerBound {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d) (hne : Nondegenerate Δ) :
    KitaokaLowerBound Δ :=
  kitaokaLowerBound_of_interior (by omega)
    (interiorCounts_of_near (by omega) hd (kim_balanced_matrix_bound (k+1))
      (nearCounts_general hK hd (hasRealChart hK hd hne)))

/-- The unweighted count in Lemma 5.1, with all arithmetic inputs discharged. -/
theorem simplex_count {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d) (hne : Nondegenerate Δ) :
    ∃ c > (0 : ℝ), ∃ D n₀ : ℕ, ∀ N R : ℕ, 0 < R → n₀ ≤ R^2 → 4*D*R ≤ N →
      c * (N:ℝ)^d * (R:ℝ)^(k*(d-(k+1))) ≤ weightedCount Δ N R (fun _ _ => 1) :=
  weightedCount_one_lower_of_kitaoka Δ (kitaokaLowerBound hK hd hne)

/-- The manuscript route through the pointwise representation estimate,
Lemma 5.1, the two arc estimates and the induction in §9, on the original simplex. -/
theorem powerSaving_paper {K d : ℕ} {Δ : Fin K → Point d}
    (hK : 3 ≤ K) (hd : 4*K+4 ≤ d) (hne : Nondegenerate Δ) : PowerSaving Δ := by
  cases K with
  | zero => omega
  | succ k =>
    exact powerSaving_of_kitaoka_and_arcs Δ hK hd (kitaokaLowerBound hK hd hne)
      ⟨2,fun _ _ hB => mixedArcBounds_of_matrix Δ (kim_balanced_matrix_bound (k+1))
        (by omega) hd hB⟩

end LottTheorems.Simplex

