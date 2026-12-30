import LottTheorems.Simplex.DyadicWindow
import LottTheorems.Simplex.NearChart
import LottTheorems.Simplex.RealChart

/-! A second route to Theorem 1.1 by comparing individual distance targets.
It requires no theta-series asymptotic or assumption on representation numbers. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeCount Filter
noncomputable section

theorem full_count_of_matrix {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d) (hΔ : StandardShape Δ)
    (hmat : BalancedMatrixBound (k+1)) :
    ∃ B : ℕ, 1 < B ∧ ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, 0 < N/B ∧
      b*(N:ℝ)^(countExponent (k+1) d) ≤ weightedCount Δ N (N/B) (fun _ _ => 1) :=
  full_count_of_interior (interiorCounts_of_near (by omega) hd hmat
    (nearCounts_of_chart hK hd hΔ.2.1 (hasRealChart hK hd hΔ.1)))

theorem powerSaving_of_matrix {K d : ℕ} {Δ : Fin K → Point d} (hK : 3 ≤ K)
    (hd : 4*K+4 ≤ d) (hΔ : Nondegenerate Δ) (hmat : BalancedMatrixBound K) :
    PowerSaving Δ := by
  cases K with
  | zero => omega
  | succ k =>
    obtain ⟨Γ,hΓ,hs⟩ := standardShape_exists hΔ (by omega)
    obtain ⟨B,hB,hcount⟩ := full_count_of_matrix hK hd hΓ hmat
    exact (powerSaving_iff_of_copies hs).mp
      (powerSaving_of_full_count Γ hK hd hmat hB hcount)

theorem powerSaving_of_kim {K d : ℕ} {Δ : Fin K → Point d} (hK : 3 ≤ K)
    (hd : 4*K+4 ≤ d) (hΔ : Nondegenerate Δ) (model : KimMeanModel (K+1)) :
    PowerSaving Δ :=
  powerSaving_of_matrix hK hd hΔ (balancedMatrixBound_of_kim model)

end
end LottTheorems.Simplex
