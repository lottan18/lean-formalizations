import LottTheorems.Cubes.DifferenceBound
import LottTheorems.Cubes.Witness

namespace LottTheorems.Cubes

/-- Corollary 1.2 from Theorem 1.1. Choose a real cutoff and take the floor
only when enumerating the integer frequencies. -/
theorem differenceEstimate_of_witnessEstimate (h : WitnessEstimate) : DifferenceEstimate := by
  intro ε hε
  obtain ⟨C, hC, hw⟩ := h (3 * ε) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro N hN A hA hfree
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  let X := (N : ℝ) ^ (1 / 3 : ℝ)
  have hx1 : 1 ≤ X := Real.one_le_rpow hN1 (by norm_num)
  have hx3 : X ^ 3 = (N : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hcut : ⌊X⌋₊ ^ 3 ≤ N := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (⌊X⌋₊ : ℝ))
      (Nat.floor_le (by linarith : 0 ≤ X)) 3
    rw [hx3] at hh
    exact_mod_cast hh
  obtain ⟨a₀, a, h₀, hbound, hp, hn⟩ := hw X hx1
  have hcard := card_le_of_cube_witness N A hA hfree ⌊X⌋₊ hcut a₀ a h₀ hp hn
  have hscale : (N : ℝ) * X ^ (-(1 / 20 : ℝ) + 3 * ε) =
      (N : ℝ) ^ ((59 / 60 : ℝ) + ε) := by
    dsimp [X]
    rw [← Real.rpow_mul hNpos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  calc
    (A.card : ℝ) ≤ (2 * (N : ℝ) + 1) * a₀ := hcard
    _ ≤ (3 * (N : ℝ)) * a₀ := mul_le_mul_of_nonneg_right (by linarith) h₀
    _ ≤ (3 * (N : ℝ)) * (C * X ^ (-(1 / 20 : ℝ) + 3 * ε)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (3 * C) * ((N : ℝ) * X ^ (-(1 / 20 : ℝ) + 3 * ε)) := by ring
    _ = (3 * C) * (N : ℝ) ^ ((59 / 60 : ℝ) + ε) := by rw [hscale]

end LottTheorems.Cubes
