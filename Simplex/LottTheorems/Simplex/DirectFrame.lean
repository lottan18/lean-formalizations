import LottTheorems.Simplex.DirectGram

/-! Integer linear maps near a scalar matrix, distinguished by their image lattices. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry
noncomputable section

def directFrameConstant (n : ℕ) : ℝ := 5 * ((n:ℝ)+1)^2

theorem directFrameConstant_one (n : ℕ) : 1 ≤ directFrameConstant n := by
  unfold directFrameConstant
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

structure DirectFrame (n M : ℕ) where
  z : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)
  g : Ambient n →ₗ[ℝ] Ambient n
  hz : ∀ x, integerEmbedding n (z x) = g (integerEmbedding n x)
  lo : ∀ x, (M:ℝ)*‖x‖ ≤ ‖g x‖
  hi : ∀ x, ‖g x‖ ≤ (directFrameConstant n * M)*‖x‖

end
end LottTheorems.Simplex
