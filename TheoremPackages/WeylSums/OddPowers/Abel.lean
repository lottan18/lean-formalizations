import OddPowers.Global
/-! Finite summation by parts for the weights in §2. We permit one
extra endpoint of the multiplier in order to keep the differences
indexed by the same interval as the sum. -/

noncomputable section
open Finset
namespace OddPowers
variable {M : ℕ} {B : ℝ}

def partialSum (f : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, f i

theorem abel (f g : ℕ → ℂ) (M : ℕ) :
    ∑ i ∈ range M, f i * g i = partialSum f M * g M +
      ∑ i ∈ range M, partialSum f (i+1) * (g i - g (i+1)) := by
  induction M with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    have h : partialSum f (n+1) = partialSum f n + f n := sum_range_succ _ _
    rw [h]
    ring

theorem abel_bound {f : ℕ → ℂ} (g : ℕ → ℂ)
    (hf : ∀ n ≤ M, ‖partialSum f n‖ ≤ B) :
    ‖∑ i ∈ range M, f i * g i‖ ≤ B * (‖g M‖ + ∑ i ∈ range M, ‖g i - g (i+1)‖) := by
  rw [abel,mul_add,mul_sum]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf M le_rfl) (norm_nonneg _)
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf (i+1) (mem_range.mp hi)) (norm_nonneg _)

theorem abel_decreasing {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hf : ∀ n ≤ M, ‖partialSum f n‖ ≤ B)
    (hg : Antitone g) (hp : 0 ≤ g M) (hu : g 0 ≤ 1) :
    ‖∑ i ∈ range M, f i * (g i:ℂ)‖ ≤ B := by
  have hB := (norm_nonneg _).trans (hf M le_rfl)
  apply (abel_bound (fun i => (g i:ℂ)) hf).trans
  have hd (i : ℕ) : ‖(g i:ℂ) - g (i+1)‖ = g i - g (i+1) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hg (Nat.le_succ i)))]
  simp_rw [hd]
  rw [sum_range_sub',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,add_sub_cancel]
  exact mul_le_of_le_one_right hB hu

end OddPowers
