import LottTheorems.Simplex.DirectFlags
import LottTheorems.Simplex.CountInput

/-! Appendix B by direct counting of integral flags. Neither a formula for
mean values on homogeneous spaces nor an asymptotic count is required. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeCount
noncomputable section

def direct_lattice_estimates {n s t : ℕ} (hn : s+t < n) : MatrixLatticeEstimates n s t where
  flagConstant := directTotalCost n (directFrameConstant n)
  flagConstant_nonneg := (directTotalCost_pos _ (directFrameConstant_one _)).le
  flagCount := fun r u hr hrs hu hut => direct_two_height hr (by omega) (by omega)

/-- Lemma B.1 for the finite integer matrix box in the trace expansion. -/
theorem direct_matrix_count {n s t : ℕ} (hn : s+t < n) (hs : 2*s ≤ n) (ht : 2*t ≤ n) :
    ∃ C > (0:ℝ), ∀ R : ℕ, 1 ≤ R →
      ((orthogonalMatrixPairs s t n R).card : ℝ) ≤ C*(R:ℝ)^(n*(s+t)-2*s*t) :=
  matrix_count_of_lattice_estimates (direct_lattice_estimates hn) hn hs ht

/-- The unconditional cut-moment input at the dimensions of §§7–9. -/
theorem direct_balanced_matrix_bound (K : ℕ) : BalancedMatrixBound K := by
  have he : K/2 + (K-K/2) = K := by omega
  unfold BalancedMatrixBound
  simpa only [he] using direct_matrix_count (n:=K+1) (s:=K/2) (t:=K-K/2)
    (by omega) (by omega) (by omega)

end
end LottTheorems.Simplex
