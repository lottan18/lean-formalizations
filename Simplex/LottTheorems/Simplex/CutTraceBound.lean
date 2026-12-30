import SimplexDensity.Spectral
import LottTheorems.Simplex.Cut
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-! The spectral trace bound at the start of §6.4. -/

namespace LottTheorems.Simplex
noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- The largest eigenvalue of the Gram matrix is controlled by its entire
positive trace moment. This holds for every rectangular matrix. -/
theorem cutOpNorm_pow_le_trace {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (K : Matrix X Y ℂ) (m : ℕ) :
    cutOpNorm K ^ (2*m) ≤ (((K * K.conjTranspose)^m).trace).re := by
  by_cases hm : m = 0
  · subst m
    simpa [Matrix.trace_one] using (show (1:ℝ) ≤ Fintype.card X by
      exact_mod_cast Fintype.card_pos (α := X))
  exact SimplexDensity.Spectral.rectangular_norm_pow_le_trace K m (Nat.pos_of_ne_zero hm)

end
end LottTheorems.Simplex
