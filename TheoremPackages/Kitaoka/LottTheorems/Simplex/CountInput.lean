import LottTheorems.Simplex.KimCounting

namespace LottTheorems.Simplex
open SimplexDensity.LatticeCount

/-- The finite assertion needed by the analytic proof, independent of the choice
of method for counting the matrices. -/
def BalancedMatrixBound (K : ℕ) : Prop :=
  ∃ C > (0:ℝ), ∀ P : ℕ, 1 ≤ P →
    ((orthogonalMatrixPairs (K/2) (K-K/2) (K+1) P).card : ℝ) ≤
      C*(P:ℝ)^((K+1)*K-2*(K/2)*(K-K/2))

theorem balancedMatrixBound_of_kim {K : ℕ} (model : KimMeanModel (K+1)) :
    BalancedMatrixBound K := balanced_count_of_kim model

end LottTheorems.Simplex
